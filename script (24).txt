"use strict";
/* Image to PDF converter — everything runs in the browser, nothing is uploaded. */

/* ---------------------------------------------------------------- settings */
const MAX_FILES = 100;
const MAX_TOTAL_BYTES = 200 * 1024 * 1024;
const MAX_TOTAL_LABEL = "200 MB";
const JPEG_QUALITY = 0.85;
const THUMB_SIDE = 120;                 // small preview size (keeps memory low)
const HEAD_BYTES = 1024 * 1024;         // bytes read to detect the real image type/size
const ACCEPTED_TYPES = new Set(["image/jpeg", "image/png", "image/webp"]);
const ACCEPTED_EXT = ["jpg", "jpeg", "png", "webp"];
const DECODE_TIMEOUT_MS = 45000;        // a stuck image can never freeze the whole job

// How many images are processed at the same time (phones get fewer, to protect memory).
function pickConcurrency() {
  const ua = navigator.userAgent || "";
  const mobile = /Android|iPhone|iPad|iPod|Mobile/i.test(ua) ||
    (navigator.maxTouchPoints > 1 && /Mac/i.test(navigator.platform || ""));
  const cores = navigator.hardwareConcurrency || 4;
  const mem = navigator.deviceMemory || 4;
  if (mem <= 2) return 1;
  if (mobile) return 2;
  return Math.max(2, Math.min(4, cores - 1));
}

// Fewer pages = higher quality, many pages = lighter on phone memory.
function pageSideFor(count) {
  if (count <= 25) return 2400;
  if (count <= 60) return 2000;
  return 1700;
}

/* ------------------------------------------- pure helpers (no DOM needed) */
// <PURE>
// Reads the EXIF "orientation" flag (1-8). Fully bounds-checked; returns 0 if unreadable.
function readExifOrientation(b, t) {
  if (t + 8 > b.length) return 0;
  const le = b[t] === 0x49 && b[t + 1] === 0x49;
  const be = b[t] === 0x4d && b[t + 1] === 0x4d;
  if (!le && !be) return 0;
  const u16 = (p) => (p + 2 > b.length ? -1 : le ? (b[p] | (b[p + 1] << 8)) : ((b[p] << 8) | b[p + 1]));
  const u32 = (p) => (p + 4 > b.length ? -1 : le
    ? ((b[p] | (b[p + 1] << 8) | (b[p + 2] << 16) | (b[p + 3] << 24)) >>> 0)
    : (((b[p] << 24) | (b[p + 1] << 16) | (b[p + 2] << 8) | b[p + 3]) >>> 0));
  const ifd = u32(t + 4);
  if (ifd < 8 || ifd < 0) return 0;
  const count = u16(t + ifd);
  if (count < 1 || count > 200) return 0;
  for (let k = 0; k < count; k++) {
    const p = t + ifd + 2 + k * 12;
    if (p + 12 > b.length) return 0;
    if (u16(p) === 0x0112) {
      const v = u16(p + 8);
      return v >= 1 && v <= 8 ? v : 0;
    }
  }
  return 0;
}

// Detects the REAL format and size from the first bytes of a file, so a wrong
// extension or a wrong MIME type from the phone can no longer break decoding.
function sniffImage(b) {
  const out = { kind: "unknown", mime: "", width: 0, height: 0, orientation: 1 };
  if (!b || b.length < 12) return out;
  const ascii = (i, n) => String.fromCharCode.apply(null, Array.from(b.subarray(i, i + n)));

  if (b[0] === 0x89 && b[1] === 0x50 && b[2] === 0x4e && b[3] === 0x47) {
    out.kind = "png"; out.mime = "image/png";
    if (b.length >= 24) {
      out.width = ((b[16] << 24) | (b[17] << 16) | (b[18] << 8) | b[19]) >>> 0;
      out.height = ((b[20] << 24) | (b[21] << 16) | (b[22] << 8) | b[23]) >>> 0;
    }
  } else if (b[0] === 0xff && b[1] === 0xd8) {
    out.kind = "jpeg"; out.mime = "image/jpeg";
    let i = 2;
    while (i + 9 < b.length) {
      if (b[i] !== 0xff) { i++; continue; }
      const m = b[i + 1];
      if (m === 0xff) { i++; continue; }
      if (m === 0xd8 || m === 0x01 || (m >= 0xd0 && m <= 0xd7)) { i += 2; continue; }
      if (m === 0xd9 || m === 0xda) break;
      const len = (b[i + 2] << 8) | b[i + 3];
      if (m === 0xe1 && ascii(i + 4, 4) === "Exif") out.orientation = readExifOrientation(b, i + 10) || 1;
      if (m >= 0xc0 && m <= 0xcf && m !== 0xc4 && m !== 0xc8 && m !== 0xcc) {
        out.height = (b[i + 5] << 8) | b[i + 6];
        out.width = (b[i + 7] << 8) | b[i + 8];
        // Phone photos are often stored sideways + a "rotate" flag; browsers apply it,
        // so the real (displayed) size has width and height swapped.
        if (out.orientation >= 5 && out.orientation <= 8) { const t = out.width; out.width = out.height; out.height = t; }
        break;
      }
      if (len < 2) break;
      i += 2 + len;
    }
  } else if (ascii(0, 4) === "RIFF" && ascii(8, 4) === "WEBP") {
    out.kind = "webp"; out.mime = "image/webp";
    if (b.length >= 30) {
      const chunk = ascii(12, 4);
      if (chunk === "VP8X") {
        out.width = 1 + (b[24] | (b[25] << 8) | (b[26] << 16));
        out.height = 1 + (b[27] | (b[28] << 8) | (b[29] << 16));
      } else if (chunk === "VP8 ") {
        out.width = (b[26] | (b[27] << 8)) & 0x3fff;
        out.height = (b[28] | (b[29] << 8)) & 0x3fff;
      } else if (chunk === "VP8L") {
        const bits = (b[21] | (b[22] << 8) | (b[23] << 16) | (b[24] << 24)) >>> 0;
        out.width = (bits & 0x3fff) + 1;
        out.height = ((bits >>> 14) & 0x3fff) + 1;
      }
    }
  } else if (ascii(4, 4) === "ftyp") {
    const brand = ascii(8, 4);
    if (brand === "avif" || brand === "avis") { out.kind = "avif"; out.mime = "image/avif"; }
    else if (["heic", "heix", "hevc", "heim", "heis", "mif1", "msf1"].indexOf(brand) !== -1) out.kind = "heic";
  } else if (ascii(0, 3) === "GIF") {
    out.kind = "gif"; out.mime = "image/gif";
  } else if (b[0] === 0x42 && b[1] === 0x4d) {
    out.kind = "bmp"; out.mime = "image/bmp";
  }
  return out;
}

// Builds a standard PDF 1.4 file. Each page holds one JPEG (kept as a Blob,
// so large documents are NOT copied into memory a second time).
// pages: [{ blob, width, height }]
function buildPdf(pages) {
  const enc = new TextEncoder();
  const parts = [];
  const offsets = [];
  let offset = 0;

  function push(p) {
    parts.push(p);
    offset += typeof p.size === "number" ? p.size : p.length;
  }
  function text(s) { return enc.encode(s); }
  function begin(num) { offsets[num] = offset; push(text(`${num} 0 obj\n`)); }
  function end() { push(text("\nendobj\n")); }

  // Header + binary marker (bytes > 127 tell tools this file is binary)
  push(new Uint8Array([0x25, 0x50, 0x44, 0x46, 0x2d, 0x31, 0x2e, 0x34, 0x0a, 0x25, 0xe2, 0xe3, 0xcf, 0xd3, 0x0a]));

  const kids = pages.map((_, i) => `${3 + i * 3} 0 R`).join(" ");
  begin(1); push(text("<< /Type /Catalog /Pages 2 0 R >>")); end();
  begin(2); push(text(`<< /Type /Pages /Kids [${kids}] /Count ${pages.length} >>`)); end();

  pages.forEach((img, i) => {
    const pageNum = 3 + i * 3, imgNum = pageNum + 1, contentNum = pageNum + 2;
    const landscape = img.width > img.height;
    const pageW = landscape ? 841.89 : 595.28;
    const pageH = landscape ? 595.28 : 841.89;
    const margin = 22;
    const scale = Math.min((pageW - margin * 2) / img.width, (pageH - margin * 2) / img.height);
    const drawW = img.width * scale, drawH = img.height * scale;
    const x = (pageW - drawW) / 2, y = (pageH - drawH) / 2;

    begin(pageNum);
    push(text(`<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${pageW.toFixed(2)} ${pageH.toFixed(2)}] ` +
      `/Resources << /XObject << /Im0 ${imgNum} 0 R >> >> /Contents ${contentNum} 0 R >>`));
    end();

    begin(imgNum);
    push(text(`<< /Type /XObject /Subtype /Image /Width ${img.width} /Height ${img.height} ` +
      `/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ${img.blob.size} >>\nstream\n`));
    push(img.blob);
    push(text("\nendstream"));
    end();

    const content = `q\n${drawW.toFixed(2)} 0 0 ${drawH.toFixed(2)} ${x.toFixed(2)} ${y.toFixed(2)} cm\n/Im0 Do\nQ`;
    const contentBytes = text(content);
    begin(contentNum);
    push(text(`<< /Length ${contentBytes.length} >>\nstream\n`));
    push(contentBytes);
    push(text("\nendstream"));
    end();
  });

  const total = 2 + pages.length * 3;
  const xrefOffset = offset;
  let xref = `xref\n0 ${total + 1}\n0000000000 65535 f \n`;
  for (let n = 1; n <= total; n++) xref += `${String(offsets[n]).padStart(10, "0")} 00000 n \n`;
  xref += `trailer\n<< /Size ${total + 1} /Root 1 0 R >>\nstartxref\n${xrefOffset}\n%%EOF\n`;
  push(text(xref));
  return new Blob(parts, { type: "application/pdf" });
}
// </PURE>

/* ------------------------------------------------------------ page elements */
const fileInput = document.getElementById("fileInput");
const dropZone = document.getElementById("dropZone");
const imageList = document.getElementById("imageList");
const emptyState = document.getElementById("emptyState");
const countBadge = document.getElementById("countBadge");
const sizeLabel = document.getElementById("sizeLabel");
const clearBtn = document.getElementById("clearBtn");
const convertBtn = document.getElementById("convertBtn");
const message = document.getElementById("message");
const progressWrap = document.getElementById("progressWrap");
const progressBar = document.getElementById("progressBar");
const progressText = document.getElementById("progressText");

let items = [];            // { id, file, info, thumbUrl, status: "checking"|"ok"|"warn"|"bad", note, removed }
let nextId = 1;
let converting = false;
let prepChain = Promise.resolve();   // thumbnails/checks run one at a time (low memory)

/* ------------------------------------------------------------------ helpers */
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

function formatBytes(bytes) {
  if (bytes < 1024 * 1024) return `${(bytes / 1024).toFixed(1)} KB`;
  return `${(bytes / (1024 * 1024)).toFixed(2)} MB`;
}
function totalBytes() { return items.reduce((sum, it) => sum + it.file.size, 0); }
function showMessage(text, type = "") {
  message.textContent = text;
  message.className = `message ${type}`;
}
function isSupported(file) {
  const ext = (file.name.split(".").pop() || "").toLowerCase();
  return ACCEPTED_TYPES.has(file.type) || ACCEPTED_EXT.indexOf(ext) !== -1;
}
function readBlob(blob) {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onload = () => resolve(new Uint8Array(reader.result));
    reader.onerror = () => reject(reader.error || new Error("The file could not be read."));
    reader.readAsArrayBuffer(blob);
  });
}
function readAsDataUrl(blob) {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onload = () => resolve(reader.result);
    reader.onerror = () => reject(reader.error || new Error("The file could not be read."));
    reader.readAsDataURL(blob);
  });
}
async function inspectFile(file) {
  const head = await readBlob(file.slice(0, HEAD_BYTES));
  return sniffImage(head);
}
// Android/phone file pickers hand out temporary file handles that can stop working a few
// seconds later ("could not be read"). So every file is copied into memory the moment it is
// selected, and all later steps (previews, conversion) use that copy, never the original handle.
const readQueue = [];
let readActive = 0;
let readWaiters = [];
function readsPending() { return readActive > 0 || readQueue.length > 0; }
function whenReadsDone() { return readsPending() ? new Promise((resolve) => readWaiters.push(resolve)) : Promise.resolve(); }
function pumpReads() {
  while (readActive < 3 && readQueue.length) {
    const item = readQueue.shift();
    readActive++;
    loadIntoMemory(item).catch(() => {}).then(() => {
      readActive--;
      pumpReads();
      scheduleUI();
      if (!readsPending()) { const waiting = readWaiters; readWaiters = []; waiting.forEach((resolve) => resolve()); }
    });
  }
}
async function loadIntoMemory(item) {
  if (item.removed) return;
  for (let attempt = 0; attempt < 4; attempt++) {
    try {
      const bytes = await readBlob(item.file);
      if (item.removed) return;
      if (!bytes.length) { item.status = "bad"; item.note = "File is empty. If it is in the cloud, download it to your device first."; return; }
      item.blob = new Blob([bytes], { type: item.file.type || "" });
      enqueuePrepare(item);
      return;
    } catch (error) {
      await sleep(250 * (attempt + 1));
    }
  }
  if (item.removed) return;
  item.status = "bad";
  item.note = "Your device could not read this file. Re-select it (if it is in the cloud, download it first).";
}
function friendlyReason(error) {
  const msg = (error && error.message) || String(error || "");
  if (/not.?readable|could not be read|permission/i.test(msg)) {
    return "Your device could not read this file. Re-select it (if it is in the cloud, download it first).";
  }
  if (/decode|source image|invalid|no size|canvas|memory/i.test(msg)) {
    return "This file is damaged or not a valid image.";
  }
  return msg || "Unknown problem.";
}

/* ------------------------------------------------------------ image decoding */
// Rejects if a promise takes too long (a stuck decode must never freeze the whole job).
function withTimeout(promise, ms, onLate) {
  return new Promise((resolve, reject) => {
    let finished = false;
    const timer = setTimeout(() => { finished = true; reject(new Error("Decoding took too long.")); }, ms);
    promise.then(
      (value) => { if (finished) { if (onLate) onLate(value); return; } finished = true; clearTimeout(timer); resolve(value); },
      (error) => { if (finished) return; finished = true; clearTimeout(timer); reject(error); }
    );
  });
}
async function bitmapFrom(blob, options) {
  const pending = options ? createImageBitmap(blob, options) : createImageBitmap(blob);
  const bmp = await withTimeout(pending, DECODE_TIMEOUT_MS, (late) => { if (late && late.close) late.close(); });
  if (!bmp.width || !bmp.height) { if (bmp.close) bmp.close(); throw new Error("Image has no size."); }
  return { source: bmp, width: bmp.width, height: bmp.height, cleanup: () => { if (bmp.close) bmp.close(); } };
}
function loadImageElement(src) {
  return new Promise((resolve, reject) => {
    const img = new Image();
    const timer = setTimeout(() => { img.onload = img.onerror = null; img.src = ""; reject(new Error("Decoding took too long.")); }, DECODE_TIMEOUT_MS);
    img.decoding = "async";
    img.onload = () => {
      clearTimeout(timer);
      if (img.naturalWidth && img.naturalHeight) resolve(img);
      else reject(new Error("Image has no size."));
    };
    img.onerror = () => { clearTimeout(timer); reject(new Error("The browser could not decode this image.")); };
    img.src = src;
  });
}

// Decodes an image already shrunk to about `maxSide` pixels (this is what keeps memory low
// and makes it fast: a 12-megapixel photo is never held in memory at full size).
// If one method fails, the next one is tried.
async function decodeImage(file, info, maxSide) {
  const blob = info && info.mime ? new Blob([file], { type: info.mime }) : file;
  const longSide = info ? Math.max(info.width, info.height) : 0;
  const bigger = longSide > maxSide;
  const hasBitmap = typeof createImageBitmap === "function";

  const resizeOptions = () => {
    const f = maxSide / longSide;
    return info.width >= info.height
      ? { resizeWidth: Math.max(1, Math.round(info.width * f)), resizeQuality: "medium" }
      : { resizeHeight: Math.max(1, Math.round(info.height * f)), resizeQuality: "medium" };
  };

  const attempts = [];
  if (hasBitmap && bigger) attempts.push(() => bitmapFrom(blob, resizeOptions()));   // 1st choice: small + fast
  if (hasBitmap) attempts.push(() => bitmapFrom(blob));                               // full size fallback
  attempts.push(async () => {
    const url = URL.createObjectURL(blob);
    try {
      const img = await loadImageElement(url);
      return {
        source: img, width: img.naturalWidth, height: img.naturalHeight,
        cleanup: () => { img.onload = img.onerror = null; img.src = ""; URL.revokeObjectURL(url); }
      };
    } catch (error) { URL.revokeObjectURL(url); throw error; }
  });
  attempts.push(async () => {
    const img = await loadImageElement(await readAsDataUrl(blob));
    return {
      source: img, width: img.naturalWidth, height: img.naturalHeight,
      cleanup: () => { img.onload = img.onerror = null; img.src = ""; }
    };
  });

  let lastError;
  for (const attempt of attempts) {
    try { return await attempt(); }
    catch (error) { lastError = error; await sleep(30); }
  }
  throw lastError || new Error("The browser could not decode this image.");
}

function canvasToBlob(canvas, quality) {
  return new Promise((resolve, reject) => {
    if (canvas.toBlob) {
      canvas.toBlob((blob) => (blob ? resolve(blob) : reject(new Error("Could not create the image (canvas)."))), "image/jpeg", quality);
    } else {
      try {
        const bin = atob(canvas.toDataURL("image/jpeg", quality).split(",")[1]);
        const bytes = new Uint8Array(bin.length);
        for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
        resolve(new Blob([bytes], { type: "image/jpeg" }));
      } catch (error) { reject(error); }
    }
  });
}

// Draws the decoded image on a white canvas and returns it as a JPEG Blob.
async function renderJpeg(file, info, maxSide, quality) {
  const decoded = await decodeImage(file, info, maxSide);
  let canvas;
  try {
    const scale = Math.min(1, maxSide / Math.max(decoded.width, decoded.height));
    const width = Math.max(1, Math.round(decoded.width * scale));
    const height = Math.max(1, Math.round(decoded.height * scale));
    canvas = document.createElement("canvas");
    canvas.width = width;
    canvas.height = height;
    const ctx = canvas.getContext("2d", { alpha: false });
    if (!ctx) throw new Error("Not enough memory to process this image (canvas).");
    ctx.fillStyle = "#ffffff";                       // white behind transparent PNG/WEBP
    ctx.fillRect(0, 0, width, height);
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = "high";
    ctx.drawImage(decoded.source, 0, 0, width, height);
    const blob = await canvasToBlob(canvas, quality);
    return { blob, width, height };
  } finally {
    if (canvas) { canvas.width = 1; canvas.height = 1; }
    decoded.cleanup();
  }
}

// One image -> one PDF page image. `sides` = the sizes to try, biggest first
// (a smaller size is only used if the device runs short of memory).
async function convertOne(item, sides) {
  const source = item.blob || item.file;
  let info = item.info;
  if (!info) {
    try { info = await inspectFile(source); } catch (e) { info = sniffImage(null); }
    item.info = info;
  }
  if (!item.file.size) throw Object.assign(new Error("File is empty. If it is in the cloud, download it to your device first."), { fatal: true });
  if (info.kind === "heic") throw Object.assign(new Error("HEIC/HEIF photo — not supported by browsers. Save it as JPG or PNG first."), { fatal: true });
  let lastError;
  for (let i = 0; i < sides.length; i++) {
    try { return await renderJpeg(source, info, sides[i], JPEG_QUALITY); }
    catch (error) {
      if (error && (error.name === "NotReadableError" || error.name === "NotFoundError")) { error.fatal = true; throw error; }
      lastError = error; if (i < sides.length - 1) await sleep(100);
    }
  }
  throw lastError;
}

/* ------------------------------------------------- list, previews, checking */
let uiQueued = false;
function scheduleUI() {
  if (uiQueued) return;
  uiQueued = true;
  requestAnimationFrame(() => { uiQueued = false; updateUI(); });
}

function enqueuePrepare(item) {
  prepChain = prepChain.then(() => prepareItem(item)).catch(() => {});
}

// Checks the file and builds a tiny preview, one image at a time.
async function prepareItem(item) {
  while (converting && !item.removed) await sleep(250);   // previews wait; conversion gets all the memory
  if (item.removed) return;
  try {
    if (!item.file.size) throw Object.assign(new Error("File is empty. If it is in the cloud, download it to your device first."), { fatal: true });
    item.info = await inspectFile(item.blob);
    if (item.info.kind === "heic") {
      throw Object.assign(new Error("HEIC/HEIF photo — not supported by browsers. Save it as JPG or PNG first."), { fatal: true });
    }
    const decoded = await decodeImage(item.blob, item.info, THUMB_SIDE * 2);
    let canvas;
    try {
      const scale = Math.min(1, THUMB_SIDE / Math.max(decoded.width, decoded.height));
      canvas = document.createElement("canvas");
      canvas.width = Math.max(1, Math.round(decoded.width * scale));
      canvas.height = Math.max(1, Math.round(decoded.height * scale));
      const ctx = canvas.getContext("2d", { alpha: false });
      ctx.fillStyle = "#ffffff";
      ctx.fillRect(0, 0, canvas.width, canvas.height);
      ctx.drawImage(decoded.source, 0, 0, canvas.width, canvas.height);
      const thumb = await canvasToBlob(canvas, 0.7);
      if (item.removed) return;
      item.thumbUrl = URL.createObjectURL(thumb);
      item.status = "ok";
    } finally {
      if (canvas) { canvas.width = 1; canvas.height = 1; }
      decoded.cleanup();
    }
  } catch (error) {
    if (item.removed) return;
    if (error && error.fatal) { item.status = "bad"; item.note = error.message; }
    else { item.status = "warn"; item.note = "Preview unavailable — will retry during conversion."; }
  }
  scheduleUI();
}

function updateUI() {
  imageList.innerHTML = "";
  emptyState.hidden = items.length > 0;
  countBadge.textContent = items.length;
  sizeLabel.textContent = items.length ? `${formatBytes(totalBytes())} of ${MAX_TOTAL_LABEL} used` : "No images selected";
  clearBtn.disabled = !items.length || converting;
  convertBtn.disabled = !items.length || converting;

  items.forEach((item, index) => {
    const row = document.createElement("div");
    row.className = "image-item" + (item.status === "bad" ? " bad" : "");

    let thumb;
    if (item.thumbUrl) {
      thumb = document.createElement("img");
      thumb.className = "thumb";
      thumb.alt = "";
      thumb.src = item.thumbUrl;
    } else {
      thumb = document.createElement("div");
      thumb.className = "thumb thumb-empty";
      thumb.textContent = item.status === "bad" ? "!" : "…";
    }

    const info = document.createElement("div");
    info.className = "file-info";
    const name = document.createElement("span");
    name.className = "file-name";
    name.textContent = item.file.name;
    const size = document.createElement("span");
    size.className = "file-size";
    size.textContent = `${formatBytes(item.file.size)} · Image ${index + 1}`;
    info.append(name, size);
    if (item.note) {
      const note = document.createElement("span");
      note.className = item.status === "bad" ? "file-error" : "file-warn";
      note.textContent = item.note;
      info.append(note);
    }

    const controls = document.createElement("div");
    controls.className = "order-controls";
    const up = document.createElement("button");
    up.className = "small-btn"; up.type = "button"; up.textContent = "↑";
    up.title = "Move up"; up.disabled = index === 0 || converting;
    up.addEventListener("click", () => moveItem(index, -1));
    const down = document.createElement("button");
    down.className = "small-btn"; down.type = "button"; down.textContent = "↓";
    down.title = "Move down"; down.disabled = index === items.length - 1 || converting;
    down.addEventListener("click", () => moveItem(index, 1));
    const remove = document.createElement("button");
    remove.className = "remove-btn"; remove.type = "button"; remove.textContent = "×";
    remove.title = "Remove image"; remove.disabled = converting;
    remove.addEventListener("click", () => removeItem(index));
    controls.append(up, down, remove);

    row.append(thumb, info, controls);
    imageList.appendChild(row);
  });
}

function moveItem(index, direction) {
  const target = index + direction;
  if (converting || target < 0 || target >= items.length) return;
  [items[index], items[target]] = [items[target], items[index]];
  updateUI();
}
function releaseItem(item) {
  item.removed = true;
  item.blob = null;
  if (item.thumbUrl) { URL.revokeObjectURL(item.thumbUrl); item.thumbUrl = null; }
}
function removeItem(index) {
  if (converting) return;
  releaseItem(items[index]);
  items.splice(index, 1);
  updateUI();
}

function addFiles(selected) {
  if (converting) return Promise.resolve();
  const incoming = Array.from(selected || []);
  if (!incoming.length) return Promise.resolve();

  const notes = [];
  let hasProblem = false;

  const supported = incoming.filter(isSupported);
  const unsupported = incoming.length - supported.length;
  if (unsupported) {
    notes.push(`${unsupported} unsupported file(s) skipped (use JPG, JPEG, PNG or WEBP).`);
    hasProblem = true;
  }

  let total = totalBytes();
  let added = 0, overCount = 0, overSize = 0;
  for (const file of supported) {
    if (items.length >= MAX_FILES) { overCount++; continue; }
    if (total + file.size > MAX_TOTAL_BYTES) { overSize++; continue; }
    const item = { id: nextId++, file, blob: null, info: null, thumbUrl: null, status: "checking", note: "", removed: false };
    items.push(item);
    total += file.size;
    added++;
    readQueue.push(item);
  }
  pumpReads();
  if (overCount) { notes.push(`${overCount} image(s) not added — the maximum is ${MAX_FILES} images.`); hasProblem = true; }
  if (overSize) { notes.push(`${overSize} image(s) not added — the total would exceed ${MAX_TOTAL_LABEL}.`); hasProblem = true; }
  if (added) notes.unshift(`${added} image(s) added.`);

  showMessage(notes.join(" "), hasProblem ? "error" : "success");
  updateUI();
  return whenReadsDone();
}

fileInput.addEventListener("change", (event) => {
  const picked = Array.from(event.target.files || []);   // copy the list first
  // keep the picker's handles alive until every file has been copied into memory, then reset
  Promise.resolve(addFiles(picked)).then(() => { fileInput.value = ""; });
});
clearBtn.addEventListener("click", () => {
  if (converting) return;
  items.forEach(releaseItem);
  items = [];
  showMessage("");
  updateUI();
});
["dragenter", "dragover"].forEach((type) => dropZone.addEventListener(type, (event) => {
  event.preventDefault(); dropZone.classList.add("dragover");
}));
["dragleave", "drop"].forEach((type) => dropZone.addEventListener(type, (event) => {
  event.preventDefault(); dropZone.classList.remove("dragover");
}));
dropZone.addEventListener("drop", (event) => addFiles(event.dataTransfer.files));

/* ---------------------------------------------------------------- converting */
function setProgress(percent, text) {
  progressWrap.hidden = false;
  progressBar.style.width = `${percent}%`;
  progressText.textContent = text;
}
function safePdfName() {
  const d = new Date();
  const pad = (n) => String(n).padStart(2, "0");
  return `converted-images-${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}.pdf`;
}
function warnBeforeLeaving(event) { event.preventDefault(); event.returnValue = ""; }

convertBtn.addEventListener("click", async () => {
  if (!items.length || converting) return;
  converting = true;
  updateUI();
  showMessage("");
  setProgress(0, "Starting…");
  window.addEventListener("beforeunload", warnBeforeLeaving);

  let wakeLock = null;                                 // keeps a phone screen awake so the job is not paused
  try { if (navigator.wakeLock) wakeLock = await navigator.wakeLock.request("screen"); } catch (e) { wakeLock = null; }

  try {
    setProgress(0, "Reading files…");
    await whenReadsDone();                             // all files must be copied into memory first
    const queue = items.filter((it) => it.status !== "bad");
    const skipped = items.filter((it) => it.status === "bad").map((it) => ({ name: it.file.name, reason: it.note }));
    const totalCount = items.length;
    const total = queue.length;
    if (!total) throw new Error("None of the selected images can be read. Remove them and add them again.");

    const pageSide = pageSideFor(total);
    let results = new Array(total);                    // results[i] belongs to queue[i], so page order is kept
    const retry = [];                                  // images that failed once (usually a memory hiccup)
    let done = 0, nextIndex = 0, failures = 0;
    let limit = pickConcurrency();
    const startWorkers = limit;
    const report = () => setProgress(Math.round((done / total) * 90), `Converting images… ${done} of ${total}`);
    report();

    // Pass 1: several images at the same time. If the device struggles, it drops to one at a time.
    const worker = async (w) => {
      while (w < limit) {
        const idx = nextIndex++;
        if (idx >= total) return;
        try {
          results[idx] = await convertOne(queue[idx], [pageSide]);
        } catch (error) {
          console.error(queue[idx].file.name, error);
          if (error && error.fatal) skipped.push({ name: queue[idx].file.name, reason: friendlyReason(error) });
          else { retry.push(idx); failures++; if (failures >= 2) limit = 1; }
        }
        done++;
        report();
      }
    };
    await Promise.all(Array.from({ length: startWorkers }, (_, w) => worker(w)));

    // Pass 2: failed images get another chance, one by one, with memory free and smaller sizes allowed.
    if (retry.length) {
      retry.sort((a, b) => a - b);
      await sleep(300);
      for (let r = 0; r < retry.length; r++) {
        const idx = retry[r];
        setProgress(90 + Math.round(((r + 1) / retry.length) * 5), `Retrying image ${r + 1} of ${retry.length}…`);
        try {
          results[idx] = await convertOne(queue[idx], [pageSide, Math.round(pageSide * 0.65), 1000]);
        } catch (error) {
          console.error(queue[idx].file.name, error);
          skipped.push({ name: queue[idx].file.name, reason: friendlyReason(error) });
        }
      }
    }

    const pages = [];
    for (let i = 0; i < total; i++) if (results[i]) pages.push(results[i]);
    if (!pages.length) throw new Error("No image could be converted. Please try different copies of the images.");

    setProgress(96, "Building PDF…");
    await sleep(0);
    const pdfBlob = buildPdf(pages);
    results = null;

    const downloadUrl = URL.createObjectURL(pdfBlob);
    const link = document.createElement("a");
    link.href = downloadUrl;
    link.download = safePdfName();
    document.body.appendChild(link);
    link.click();
    link.remove();
    setTimeout(() => URL.revokeObjectURL(downloadUrl), 120000);

    setProgress(100, "PDF ready!");
    if (skipped.length) {
      const shown = skipped.slice(0, 5).map((s) => `${s.name} (${s.reason})`).join("; ");
      const more = skipped.length > 5 ? ` and ${skipped.length - 5} more` : "";
      showMessage(`PDF created with ${pages.length} of ${totalCount} images (${formatBytes(pdfBlob.size)}). Skipped: ${shown}${more}.`, "warn");
    } else {
      showMessage(`PDF created: ${pages.length} page(s), ${formatBytes(pdfBlob.size)}. Your download should start automatically.`, "success");
    }
  } catch (error) {
    console.error(error);
    showMessage(error.message || "Something went wrong while creating the PDF.", "error");
  } finally {
    if (wakeLock && wakeLock.release) { try { wakeLock.release(); } catch (e) {} }
    window.removeEventListener("beforeunload", warnBeforeLeaving);
    converting = false;
    updateUI();
    setTimeout(() => { progressWrap.hidden = true; progressBar.style.width = "0%"; }, 2200);
  }
});

updateUI();

