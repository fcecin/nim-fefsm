// Lays out all site state diagrams with Graphviz (WASM) and writes
// `docs/assets/data.js` from `tmp/docsgen/raw.json`.

import { instance } from "@viz-js/viz";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "..", "..");
const raw = JSON.parse(fs.readFileSync(path.join(root, "tmp/docsgen/raw.json"), "utf8"));
const viz = await instance();

const fetchModel = raw.machines["fetch-full"];
const assets = path.join(root, "docs/assets");
fs.writeFileSync(path.join(assets, "fetch-full-dot.svg"), viz.renderString(fetchModel.dot, { format: "svg" }));
const mermaidSource = fetchModel.mermaidNoAmbient;
const mermaidFile = path.join(assets, "fetch-full-mermaid.svg");
const configFile = path.join(here, "mermaid.json");
const stamp =
  "<!-- render-sha256: " +
  createHash("sha256").update(mermaidSource).update(fs.readFileSync(configFile)).digest("hex") +
  " -->";
if (!fs.existsSync(mermaidFile) || !fs.readFileSync(mermaidFile, "utf8").startsWith(stamp)) {
  let svg;
  try {
    svg = execFileSync("mmdc", ["-q", "-i", "-", "-o", "-", "-e", "svg", "-I", "fetch", "-c", configFile], {
      input: mermaidSource,
      encoding: "utf8",
    });
  } catch (err) {
    if (err && err.code === "ENOENT") {
      throw new Error("mmdc (from @mermaid-js/mermaid-cli) is not on PATH; install it to regenerate " + mermaidFile);
    }
    throw err;
  }
  fs.writeFileSync(mermaidFile, stamp + "\n" + svg);
}

const NODE_FONT = 13;
const EDGE_FONT = 11;
const STATE_FONT = 10;
const CHAR = 0.6;
const LINE = 1.35;
const LABEL_LINE = 1.2;

function quote(text) {
  return '"' + text.replace(/\\/g, "\\\\").replace(/"/g, '\\"') + '"';
}

function hiddenAmbient(m, state, trigger) {
  return m.ambient[state].includes(trigger) && !m.localTriggers[state].includes(trigger);
}

function visibleTriggers(m, state, row, showAmbient) {
  if (showAmbient) return row.triggers;
  return row.triggers.filter((t) => !hiddenAmbient(m, state, t));
}

function labelOf(m, state, row, showAmbient) {
  const triggers = visibleTriggers(m, state, row, showAmbient).map((t) => m.triggers[t]);
  let text = triggers.length === 1 ? triggers[0] : "{" + triggers.join(", ") + "}";
  const gterms = [
    ...row.guards.map((g) => m.guards[g]),
    ...(row.negated || []).map((g) => "!" + m.guards[g]),
  ];
  if (gterms.length > 0) text += "[" + gterms.join(", ") + "]";
  if (row.effects.length > 0) text += " / {" + row.effects.map((e) => m.effects[e]).join(", ") + "}";
  return text;
}

const WRAP = 34;

function wrap(text) {
  if (text.length <= WRAP) return [text];
  const out = [];
  let line = "";
  for (const piece of text.split(/(?<=, )/)) {
    if (line && (line + piece).trimEnd().length > WRAP) {
      out.push(line.trimEnd());
      line = "  " + piece;
    } else line += piece;
  }
  if (line) out.push(line.trimEnd());
  return out;
}

function stateLines(m, state) {
  const out = [];
  if (m.entries[state].length) out.push("entry / {" + m.entries[state].map((e) => m.effects[e]).join(", ") + "}");
  if (m.exits[state].length) out.push("exit / {" + m.exits[state].map((e) => m.effects[e]).join(", ") + "}");
  return out.flatMap(wrap);
}

function isAmbientOnly(m, state, row) {
  return row.triggers.length > 0 && visibleTriggers(m, state, row, false).length === 0;
}

function internalRows(m, state, showAmbient) {
  const out = [];
  m.rows[state].forEach((row, rank) => {
    if (!row.internal || (!showAmbient && isAmbientOnly(m, state, row))) return;
    out.push({ rank, lines: wrap(labelOf(m, state, row, showAmbient)) });
  });
  return out;
}

function points(text) {
  return text.split(" ").map((p) => p.split(",").map(Number));
}

function regionLines(m, r) {
  const out = [r.name];
  if (r.entries && r.entries.length) {
    out.push("entry / {" + r.entries.map((e) => m.effects[e]).join(", ") + "}");
  }
  if (r.exits && r.exits.length) {
    out.push("exit / {" + r.exits.map((e) => m.effects[e]).join(", ") + "}");
  }
  return out;
}

function regionForest(m) {
  const regs = m.regions || [];
  const sets = regs.map((r) => new Set(r.states));
  if (sets.some((s) => s.size === 0)) return { ok: false, parents: [] };
  const isSub = (a, b) => [...a].every((x) => b.has(x));
  const overlaps = (a, b) => [...a].some((x) => b.has(x));
  for (let i = 0; i < regs.length; i++) {
    for (let j = i + 1; j < regs.length; j++) {
      if (overlaps(sets[i], sets[j])) {
        if (sets[i].size === sets[j].size || (!isSub(sets[i], sets[j]) && !isSub(sets[j], sets[i]))) {
          return { ok: false, parents: [] };
        }
      }
    }
  }
  const parents = regs.map((_, i) => {
    let best = -1;
    let bestSize = Infinity;
    for (let j = 0; j < regs.length; j++) {
      if (i !== j && isSub(sets[i], sets[j]) && sets[j].size < bestSize) {
        best = j;
        bestSize = sets[j].size;
      }
    }
    return best;
  });
  return { ok: true, parents };
}

function layout(m, options = {}) {
  const showAmbient = Boolean(options.showAmbient);
  const groups = new Map();
  m.rows.forEach((rows, state) => {
    rows.forEach((row, rank) => {
      if ((!showAmbient && isAmbientOnly(m, state, row)) || row.internal) return;
      const key = state + ">" + row.target;
      if (!groups.has(key)) groups.set(key, { from: state, to: row.target, rows: [] });
      groups.get(key).rows.push({ rank, label: labelOf(m, state, row, showAmbient) });
    });
  });
  let used = new Set([m.initial, ...m.final]);
  for (const g of groups.values()) {
    used.add(g.from);
    used.add(g.to);
  }
  m.rows.forEach((rows, state) => {
    if (rows.length > 0) used.add(state);
    rows.forEach((row) => used.add(row.target));
  });
  const ambientFor = (s) => {
    if (showAmbient) return [];
    const amb = new Set();
    m.rows[s].forEach((row) => {
      row.triggers.forEach((t) => {
        if (hiddenAmbient(m, s, t)) amb.add(m.triggers[t]);
      });
    });
    return [...amb];
  };
  const dot = [
    "digraph G {",
    `rankdir=${options.rankdir ?? "LR"}; nodesep=${options.nodesep ?? 0.45}; ranksep=${options.ranksep ?? 0.55}; pad=0.15;`,
    `node [shape=box, fixedsize=true, fontname=Courier, fontsize=${NODE_FONT}, height=0.44];`,
    `edge [fontname=Courier, fontsize=${EDGE_FONT}, arrowsize=0.7];`,
    'start [shape=point, width=0.1, label=""];',
  ];
  const nodeLine = (s) => {
    const name = m.states[s];
    const amb = ambientFor(s);
    const ambLine = amb.length ? ["ambient: " + amb.join(", ")] : [];
    const effects = [...stateLines(m, s), ...internalRows(m, s, showAmbient).flatMap((r) => r.lines), ...ambLine];
    const textWidth = Math.max(name.length * CHAR * NODE_FONT, ...effects.map((l) => l.length * CHAR * STATE_FONT));
    const width = (textWidth + 30) / 72;
    const extra = m.final.includes(s) ? 0.12 : 0;
    const height = 0.44 + (effects.length * STATE_FONT * LINE) / 72;
    return `s${s} [label=${quote(name)}, width=${(width + extra).toFixed(3)}, height=${(height + extra).toFixed(3)}];`;
  };
  const drawnRegions = [];
  const inRegion = new Set();
  const forest = regionForest(m);
  if ((m.regions || []).length > 0 && forest.ok) {
    const emitRegion = (idx, indent) => {
      const r = m.regions[idx];
      const members = r.states.filter((s) => used.has(s));
      if (members.length === 0) return;
      const drawIdx = drawnRegions.length;
      const lines = regionLines(m, r);
      drawnRegions.push({ id: "cluster_r" + drawIdx, name: r.name, lines });
      dot.push(`${indent}subgraph cluster_r${drawIdx} {`);
      dot.push(`${indent}  label=${quote(lines.join("\n"))}; labeljust=l; fontname=Courier; fontsize=${STATE_FONT}; margin=14;`);
      const childCovered = new Set();
      forest.parents.forEach((p, child) => {
        if (p === idx) m.regions[child].states.forEach((s) => childCovered.add(s));
      });
      for (const s of members) {
        inRegion.add(s);
        if (!childCovered.has(s)) dot.push(`${indent}  ` + nodeLine(s));
      }
      forest.parents.forEach((p, child) => {
        if (p === idx) emitRegion(child, indent + "  ");
      });
      dot.push(`${indent}}`);
    };
    forest.parents.forEach((p, idx) => {
      if (p === -1) emitRegion(idx, "");
    });
  }
  for (const s of used) {
    if (!inRegion.has(s)) dot.push(nodeLine(s));
  }
  const startEffects = m.startEffects.map((e) => m.effects[e]);
  const startText = startEffects.length ? "/ {" + startEffects.join(", ") + "}" : "";
  const startLabel = startText ? `, label=${quote(startText)}` : "";
  dot.push(`start -> s${m.initial} [id="start", arrowsize=0.6${startLabel}];`);
  const edges = [...groups.values()];
  edges.forEach((g, i) => {
    for (const r of g.rows) r.lines = wrap(r.label);
    const label = g.rows.flatMap((r) => r.lines).join("\\l") + "\\l";
    dot.push(`s${g.from} -> s${g.to} [id="e${i}", label=${quote(label).replace(/\\\\l/g, "\\l")}];`);
  });
  dot.push("}");
  const out = viz.renderJSON(dot.join("\n"));
  const [, , width, height] = out.bb.split(",").map(Number);
  const flip = (p) => [p[0], height - p[1]];
  const nodes = {};
  const regions = [];
  let start = null;
  for (const o of out.objects) {
    if (o.name && o.name.startsWith("cluster_r") && o.bb) {
      const meta = drawnRegions.find((r) => r.id === o.name);
      if (meta) {
        const [x0, y0, x1, y1] = o.bb.split(",").map(Number);
        const [lx, ty] = flip([x0, y1]);
        const [rx, by] = flip([x1, y0]);
        regions.push({ name: meta.name, lines: meta.lines, x: lx, y: ty, w: rx - lx, h: by - ty });
      }
      continue;
    }
    if (!o.pos) continue;
    const [x, y] = flip(o.pos.split(",").map(Number));
    if (o.name === "start") {
      start = { x, y };
      continue;
    }
    const id = Number(o.name.slice(1));
    const ambient = new Set();
    if (!showAmbient) {
      m.rows[id].forEach((row) => {
        row.triggers.forEach((t) => {
          if (hiddenAmbient(m, id, t)) ambient.add(m.triggers[t]);
        });
      });
    }
    nodes[id] = {
      x,
      y,
      w: Number(o.width) * 72,
      h: Number(o.height) * 72,
      effects: stateLines(m, id),
      internal: internalRows(m, id, showAmbient),
      ambient: [...ambient],
    };
  }
  const paths = {};
  for (const e of out.edges) {
    let spec = e.pos;
    let end = null;
    const parts = spec.split(" ");
    let i = 0;
    if (parts[0].startsWith("e,")) {
      end = flip(parts[0].slice(2).split(",").map(Number));
      i = 1;
    }
    const pts = points(parts.slice(i).join(" ")).map(flip);
    let d = `M${pts[0][0].toFixed(1)},${pts[0][1].toFixed(1)}`;
    for (let k = 1; k + 2 < pts.length; k += 3) {
      d += ` C${pts[k][0].toFixed(1)},${pts[k][1].toFixed(1)} ${pts[k + 1][0].toFixed(1)},${pts[k + 1][1].toFixed(1)} ${pts[k + 2][0].toFixed(1)},${pts[k + 2][1].toFixed(1)}`;
    }
    const last = pts[pts.length - 1];
    const tip = end ?? last;
    const lp = e.lp ? flip(e.lp.split(",").map(Number)) : null;
    paths[e.id] = { d, tip, back: last, lp };
  }
  return {
    width,
    height,
    nodes,
    regions,
    start: start && { ...start, ...paths.start, text: startText },
    edges: edges.map((g, i) => ({
      from: g.from,
      to: g.to,
      rows: g.rows.map((r) => r.rank),
      lines: g.rows.map((r) => r.lines),
      d: paths["e" + i].d,
      tip: paths["e" + i].tip,
      back: paths["e" + i].back,
      label: paths["e" + i].lp,
    })),
    fonts: { node: NODE_FONT, edge: EDGE_FONT, state: STATE_FONT, char: CHAR, line: LINE, label: LABEL_LINE },
  };
}

function optionsOf(name) {
  if (name === "fetch-driver" || name === "fetch") return { showAmbient: true };
  if (name === "send" || name.startsWith("pr/")) return { big: true, nodesep: 0.3, ranksep: 0.45 };
  if (name === "checkout") return { showAmbient: false, nodesep: 0.4, ranksep: 0.55 };
  return {};
}

const BOARD = 820;
const data = { machines: raw.machines, layouts: {} };
for (const [name, m] of Object.entries(raw.machines)) {
  const options = optionsOf(name);
  let best = layout(m, options);
  if (best.width > BOARD) {
    const down = layout(m, { ...options, rankdir: "TB" });
    const better = options.big ? down.width * down.height < best.width * best.height : down.width < best.width;
    if (better) best = down;
  }
  data.layouts[name] = best;
}
for (const [key, value] of Object.entries(raw)) {
  if (!(key in data)) data[key] = value;
}
const target = path.join(root, "docs/assets/data.js");
fs.writeFileSync(
  target,
  "// Generated by `nimble docs`. Do not edit by hand.\nwindow.FEFSM = " + JSON.stringify(data) + ";\n",
);
console.log("wrote", path.relative(root, target), Object.keys(data.layouts).length, "layouts");
