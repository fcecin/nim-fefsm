// Assembles `docs/index.html` from `docs/src/index.html`, expanding declarative
// `<snippet ... />` and `<output-snippet ... />` tags directly from compiled
// repository files (`examples/`, `examples/expected/`, `tests/`, `docs/gen/`).
// Zero manual line-number pasting; output stays 100% static and self-contained.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "..", "..");
const srcPath = path.join(root, "docs/src/index.html");
const outPath = path.join(root, "docs/index.html");

function escapeHtml(text) {
  return text.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

function escapeAttr(text) {
  return escapeHtml(String(text)).replace(/"/g, "&quot;");
}

function unescapeAttr(text) {
  return text.replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&");
}

function parseAttrs(raw) {
  const attrs = {};
  const rx = /([a-zA-Z0-9_-]+)(?:=(?:"([^"]*)"|'([^']*)'))?/g;
  let m;
  while ((m = rx.exec(raw))) {
    const val = m[2] !== undefined ? m[2] : m[3];
    attrs[m[1]] = val === undefined ? true : unescapeAttr(val);
  }
  return attrs;
}

function matchLine(line, needle) {
  return line === needle || line.trim() === needle.trim() || line.trim().startsWith(needle.trim());
}

const SNIPPET_ATTRS = new Set(["file", "from", "to", "after", "to-after", "class", "variant", "machine", "when", "hidden"]);
const OUTPUT_ATTRS = new Set(["example", "from", "to", "after", "to-after", "caption"]);

function checkAttrs(tag, attrs, allowed) {
  for (const key of Object.keys(attrs)) {
    if (!allowed.has(key)) {
      throw new Error(`<${tag}> has unknown attribute "${key}"`);
    }
  }
}

function sliceLines(filePath, fromText, toText, afterText, toAfterText, label) {
  const lines = fs.readFileSync(filePath, "utf8").replace(/\r\n/g, "\n").split("\n");
  if (lines.length && lines[lines.length - 1] === "") lines.pop();
  let floor = 0;
  if (afterText) {
    const idx = lines.findIndex((l) => matchLine(l, afterText));
    if (idx < 0) throw new Error(`snippet ${label}: could not find after line "${afterText}" in ${filePath}`);
    floor = idx + 1;
  }
  let start = floor;
  if (fromText) {
    start = lines.findIndex((l, i) => i >= floor && (l === fromText || l.trim() === fromText.trim()));
    if (start < 0) start = lines.findIndex((l, i) => i >= floor && matchLine(l, fromText));
    if (start < 0) {
      throw new Error(`snippet ${label}: could not find start line "${fromText}" in ${filePath}`);
    }
  }
  let endFloor = start;
  if (toAfterText) {
    if (!toText) {
      throw new Error(`snippet ${label}: "to-after" requires a "to" attribute`);
    }
    const idx = lines.findIndex((l, i) => i >= start && matchLine(l, toAfterText));
    if (idx < 0) throw new Error(`snippet ${label}: could not find to-after line "${toAfterText}" after line ${start + 1} in ${filePath}`);
    endFloor = idx + 1;
  }
  let end = lines.length - 1;
  if (toText) {
    end = lines.findIndex((l, i) => i >= endFloor && (l === toText || l.trim() === toText.trim()));
    if (end < 0) end = lines.findIndex((l, i) => i >= endFloor && matchLine(l, toText));
    if (end < 0) {
      throw new Error(`snippet ${label}: could not find end line "${toText}" after line ${endFloor + 1} in ${filePath}`);
    }
  }
  return { first: start + 1, lines: lines.slice(start, end + 1) };
}

function computeWhen(lines, first, names) {
  const map = {};
  for (const name of names) {
    const nums = [];
    let i = 0;
    while (i < lines.length) {
      if (lines[i].trim() === "if " + name + ":") {
        const indent = lines[i].length - lines[i].trimStart().length;
        nums.push(first + i);
        i++;
        while (i < lines.length) {
          if (lines[i].trim() === "") {
            let j = i + 1;
            while (j < lines.length && lines[j].trim() === "") j++;
            if (j < lines.length && lines[j].length - lines[j].trimStart().length > indent) {
              i++;
              continue;
            }
            break;
          }
          if (lines[i].length - lines[i].trimStart().length > indent) {
            nums.push(first + i);
            i++;
          } else {
            break;
          }
        }
      } else {
        i++;
      }
    }
    if (nums.length === 0) throw new Error(`when="${name}": no "if ${name}:" lines found`);
    map[name] = nums;
  }
  return JSON.stringify(map);
}

let html = fs.readFileSync(srcPath, "utf8");
let snippetCount = 0;
let outputCount = 0;

html = html.replace(/<snippet\s+((?:[^>"']|"[^"]*"|'[^']*')*?)\s*\/>/g, (_, rawAttrs) => {
  const a = parseAttrs(rawAttrs);
  checkAttrs("snippet", a, SNIPPET_ATTRS);
  if (!a.file) throw new Error("<snippet> requires file attribute");
  const abs = path.join(root, a.file);
  const { first, lines } = sliceLines(abs, a.from, a.to, a.after, a["to-after"], a.file);
  const cls = a.class ? `code ${a.class}` : "code";
  const parts = [`class="${escapeAttr(cls)}"`];
  if (a.variant) parts.push(`data-variant="${escapeAttr(a.variant)}"`);
  parts.push(`data-file="${escapeAttr(a.file)}"`);
  parts.push(`data-line="${first}"`);
  if (a.machine) parts.push(`data-machine="${escapeAttr(a.machine)}"`);
  if (a.when) {
    const names = String(a.when).split(",").map((s) => s.trim()).filter(Boolean);
    parts.push(`data-when="${escapeAttr(computeWhen(lines, first, names))}"`);
  }
  if (a.hidden) parts.push("hidden");
  snippetCount++;
  return `<pre ${parts.join(" ")}><code>${escapeHtml(lines.join("\n"))}</code></pre>`;
});

html = html.replace(/<output-snippet\s+((?:[^>"']|"[^"]*"|'[^']*')*?)\s*\/>/g, (_, rawAttrs) => {
  const a = parseAttrs(rawAttrs);
  checkAttrs("output-snippet", a, OUTPUT_ATTRS);
  if (!a.example) throw new Error("<output-snippet> requires example attribute");
  const abs = path.join(root, "examples/expected", a.example + ".txt");
  const { lines } = sliceLines(abs, a.from, a.to, a.after, a["to-after"], a.example);
  const caption = a.caption || `Output of examples/${a.example}.nim`;
  outputCount++;
  return `<div class="output" data-output="${escapeAttr(a.example)}"><span class="caption">${escapeHtml(caption)}</span><pre>${escapeHtml(lines.join("\n"))}</pre></div>`;
});

const leftover = html.match(/<(?:snippet|output-snippet)\b[^>]*>/);
if (leftover) {
  throw new Error(`unexpanded directive tag left in docs/index.html: ${leftover[0]}`);
}

const banner = "<!-- Generated from docs/src/index.html by `nimble docs` (docs/gen/assemble.mjs). Do not edit directly. -->\n";
fs.writeFileSync(outPath, banner + html);
console.log(`assembled docs/index.html (${snippetCount} code snippets, ${outputCount} output blocks)`);
