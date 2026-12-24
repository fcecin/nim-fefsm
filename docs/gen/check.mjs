// Verifies `docs/assets/sim.js` against reference traces from the Nim library.

import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "..", "..");
const context = {};
context.window = context;
context.globalThis = context;
vm.createContext(context);
vm.runInContext(fs.readFileSync(path.join(root, "docs/assets/data.js"), "utf8"), context);
vm.runInContext(fs.readFileSync(path.join(root, "docs/assets/sim.js"), "utf8"), context);
const D = context.FEFSM;
const S = context.FEFSMSim;
const expected = JSON.parse(fs.readFileSync(path.join(root, "tmp/docsgen/expected.json"), "utf8"));

let failures = 0;
let checks = 0;
const counts = {
  steps: 0,
  coverage: 0,
  driverRuns: 0,
  constraints: 0,
  constraintSteps: 0,
  layouts: 0,
};
let activeSection = "steps";

function same(what, got, want) {
  checks++;
  counts[activeSection]++;
  const a = JSON.stringify(got);
  const b = JSON.stringify(want);
  if (a !== b) {
    failures++;
    if (failures <= 20) console.log(`DIFFERENT ${what}\n  site:    ${a}\n  library: ${b}`);
  }
}

activeSection = "steps";
for (const [name, list] of Object.entries(expected.steps)) {
  const m = D.machines[name];
  if (!m) throw new Error("missing machine in site data: " + name);
  for (const x of list) {
    if (x.start) {
      const r = S.start(m);
      same(name + " start target", r.target, x.target);
      same(name + " start effects", r.effects, x.effects);
      same(name + " start during", r.during, x.during);
      same(name + " start entries", r.entries, x.entries);
      continue;
    }
    const r = S.step(m, x.state, x.trigger, new Set(x.facts));
    const where = `${name} ${m.states[x.state]} ${m.triggers[x.trigger]} facts ${JSON.stringify(x.facts)}`;
    same(where + " rank", r.rank, x.rank);
    same(where + " target", r.target, x.target);
    same(where + " effects", r.effects, x.effects);
    same(where + " exits", r.exits, x.exits);
    same(where + " during", r.during, x.during);
    same(where + " entries", r.entries, x.entries);
    same(where + " asked", r.asked, x.asked);
    same(where + " print", r.print, x.print);
  }
}

activeSection = "coverage";
for (const run of expected.coverage) {
  const m = D.machines[run.machine];
  if (!m) throw new Error("missing machine in site data: " + run.machine);
  let state = m.initial;
  const fired = new Map();
  for (const x of run.steps) {
    const trigger = m.triggers.indexOf(x.trigger);
    if (trigger < 0) throw new Error(`machine ${run.machine} has no trigger ${x.trigger}`);
    const r = S.step(m, state, trigger, new Set(x.facts));
    S.record(fired, r);
    state = r.target;
  }
  same(
    `coverage of ${run.machine}: ` + run.steps.map((x) => x.trigger).join(" "),
    S.missed(m, fired).map((x) => ({ text: x.text, rank: x.rank, triggers: x.triggers })),
    run.missed,
  );
}

activeSection = "driverRuns";
const driver = D.machines["fetch-driver"];
const edges = D.layouts["fetch-driver"].edges;
for (const run of D.driverRuns) {
  let state = driver.initial;
  for (const event of run.events.filter((e) => e.text.includes(" --> "))) {
    const rank = driver.rows[state].findIndex((row) => row.text === event.text);
    const edge = edges.find((e) => e.from === state && e.rows.includes(rank));
    same(run.name + ": " + event.text, edge ? driver.states[edge.to] : null, event.text.split(" --> ")[1]);
    if (!edge) break;
    state = edge.to;
  }
}

activeSection = "constraints";
for (const [name, list] of Object.entries(expected.constraints)) {
  const m = D.machines[name];
  if (!m) throw new Error("missing constrained machine in site data: " + name);
  for (const c of list) {
    const facts = new Set(c.facts);
    same(`${name} constraint ${JSON.stringify(c.facts)}`, S.isValidFacts(m, facts), c.valid);
    same(
      `${name} constraintViolations ${JSON.stringify(c.facts)}`,
      S.constraintViolations(m, facts).length === 0,
      c.valid,
    );
  }
}

activeSection = "constraintSteps";
for (const [name, list] of Object.entries(expected.constraintSteps)) {
  const m = D.machines[name];
  if (!m) throw new Error("missing constrained machine in site data: " + name);
  for (const c of list) {
    const r = S.step(m, c.state, c.trigger, new Set(c.facts));
    same(
      `${name} constraintStep ${m.states[c.state]} ${m.triggers[c.trigger]} ${JSON.stringify(c.facts)}`,
      r.constraintViolation,
      c.constraintViolation,
    );
  }
}

activeSection = "layouts";
for (const [name, m] of Object.entries(D.machines)) {
  const L = D.layouts[name];
  same(`layout exists for ${name}`, Boolean(L), true);
  if (!L) continue;
  same(`layout ${name} has initial node`, Boolean(L.nodes[m.initial]), true);
  const edgeRows = new Set();
  for (const e of L.edges || []) {
    for (const rank of e.rows) edgeRows.add(`${e.from}:${rank}`);
  }
  const intRows = new Set();
  for (const [sKey, n] of Object.entries(L.nodes || {})) {
    for (const r of n.internal || []) intRows.add(`${sKey}:${r.rank}`);
  }
  const showAmbient = name === "fetch" || name === "fetch-driver";
  m.rows.forEach((rows, s) => {
    rows.forEach((row, rank) => {
      const visible = showAmbient
        ? row.triggers
        : row.triggers.filter((t) => !(m.ambient[s].includes(t) && !m.localTriggers[s].includes(t)));
      if (row.triggers.length > 0 && visible.length === 0) return;
      const key = `${s}:${rank}`;
      if (row.internal) {
        same(`layout ${name} internal row ${key}`, intRows.has(key), true);
      } else {
        same(`layout ${name} edge row ${key}`, edgeRows.has(key), true);
      }
    });
  });
}

for (const [section, count] of Object.entries(counts)) {
  if (count === 0) {
    console.log(`section ${section} ran 0 checks`);
    failures++;
  }
}

console.log(
  `${checks - counts.layouts} parity checks, ${counts.layouts} layout checks, ${failures} different`
);
if (checks === 0) {
  console.log("no checks ran");
  process.exit(1);
}
process.exit(failures === 0 ? 0 : 1);
