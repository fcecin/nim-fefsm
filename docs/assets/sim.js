// Browser simulator mirroring `fefsm/fsm_core` (`step`, `start`) and
// `fefsm/fsm_coverage` (`record`, `missed`), including negated guards and region
// boundary entry/exit effects. Verified against the Nim library by
// `docs/gen/check.mjs`.

(function (root) {
  "use strict";

  function accepts(m, state) {
    return new Set([...m.localTriggers[state], ...m.ambient[state]]);
  }

  function step(m, state, trigger, facts = new Set()) {
    const asked = [];
    const known = new Set();
    const holding = new Set();
    let constraintViolation = false;
    if (!(m.final || []).includes(state) && accepts(m, state).has(trigger)) {
      const rows = m.rows[state];
      for (let rank = 0; rank < rows.length; rank++) {
        const row = rows[rank];
        if (!row.triggers.includes(trigger)) continue;
        const pos = new Set(row.guards || []);
        const neg = new Set(row.negated || []);
        let contradictory = false;
        for (const g of pos) {
          if (neg.has(g)) {
            contradictory = true;
            break;
          }
        }
        if (contradictory) continue;
        const needed = [...new Set([...pos, ...neg])].sort((a, b) => a - b);
        let fires = true;
        for (const g of needed) {
          if (!known.has(g)) {
            known.add(g);
            asked.push(m.guards[g]);
            if (facts.has(g)) holding.add(g);
          }
          if ((pos.has(g) && !holding.has(g)) || (neg.has(g) && holding.has(g))) {
            fires = false;
            break;
          }
        }
        if (!fires) continue;
        const constraintViolation = !isValidPartialFacts(m, known, holding);
        const name = (ids) => ids.map((e) => m.effects[e]);
        const regions = m.regions || [];
        let exits = [];
        let entries = [];
        if (!row.internal) {
          exits = name(m.exits[state]);
          for (let i = regions.length - 1; i >= 0; i--) {
            const r = regions[i];
            if (r.states.includes(state) && !r.states.includes(row.target)) {
              exits.push(...name(r.exits));
            }
          }
          for (let i = 0; i < regions.length; i++) {
            const r = regions[i];
            if (!r.states.includes(state) && r.states.includes(row.target)) {
              entries.push(...name(r.entries));
            }
          }
          entries.push(...name(m.entries[row.target]));
        }
        const during = name(row.effects);
        return {
          rank,
          source: state,
          target: row.target,
          trigger,
          exits,
          during,
          entries,
          effects: [...exits, ...during, ...entries],
          asked,
          constraintViolation,
          print: row.text,
        };
      }
      constraintViolation = !isValidPartialFacts(m, known, holding);
    }
    const name = m.states[state];
    return {
      rank: -1,
      source: state,
      target: state,
      trigger,
      exits: [],
      during: [],
      entries: [],
      effects: [],
      asked,
      constraintViolation,
      print: `unhandled ${name} -- ${m.triggers[trigger]}`,
    };
  }

  function start(m) {
    const name = (ids) => ids.map((e) => m.effects[e]);
    const during = name(m.startEffects);
    const entries = [];
    for (const r of m.regions || []) {
      if (r.states.includes(m.initial)) {
        entries.push(...name(r.entries));
      }
    }
    entries.push(...name(m.entries[m.initial]));
    return {
      target: m.initial,
      during,
      entries,
      effects: [...during, ...entries],
    };
  }

  function record(fired, r) {
    if (r.rank < 0) return;
    const key = r.source + ":" + r.rank;
    if (!fired.has(key)) fired.set(key, new Set());
    fired.get(key).add(r.trigger);
  }

  function missed(m, fired) {
    const out = [];
    m.rows.forEach((rows, state) =>
      rows.forEach((row, rank) => {
        const done = fired.get(state + ":" + rank) || new Set();
        const missing = row.triggers.filter((t) => !done.has(t));
        if (missing.length > 0) {
          out.push({ state, rank, text: row.text, triggers: missing.map((t) => m.triggers[t]) });
        }
      }),
    );
    return out;
  }

  function solveStep(exclusives, exhaustives, implications, t0, f0) {
    const t = new Set(t0);
    const f = new Set(f0);
    let changed = true;
    while (changed) {
      changed = false;
      for (const g of t) if (f.has(g)) return false;
      for (const [a, b] of implications) {
        if (t.has(a) && !t.has(b)) { t.add(b); changed = true; }
        if (f.has(b) && !f.has(a)) { f.add(a); changed = true; }
      }
      for (const group of exclusives) {
        const active = group.filter((g) => t.has(g));
        if (active.length > 1) return false;
        if (active.length === 1) {
          for (const g of group) {
            if (g !== active[0] && !f.has(g)) { f.add(g); changed = true; }
          }
        }
      }
      for (const group of exhaustives) {
        const rem = group.filter((g) => !f.has(g));
        if (rem.length === 0) return false;
        if (rem.length === 1 && !t.has(rem[0])) { t.add(rem[0]); changed = true; }
      }
    }
    for (const g of t) if (f.has(g)) return false;
    for (const group of exhaustives) {
      if (!group.some((g) => t.has(g))) {
        for (const g of group.filter((x) => !f.has(x))) {
          const nextT = new Set(t);
          nextT.add(g);
          if (solveStep(exclusives, exhaustives, implications, nextT, f)) return true;
        }
        return false;
      }
    }
    return true;
  }

  function isValidPartialFacts(m, askedIds, holdingIds) {
    const exclusives = m.exclusives || [];
    const exhaustives = m.exhaustives || [];
    const implications = m.implications || [];
    if (!exclusives.length && !exhaustives.length && !implications.length) return true;
    const t = new Set();
    const f = new Set();
    for (const g of askedIds) {
      if (holdingIds.has(g)) t.add(g);
      else f.add(g);
    }
    return solveStep(exclusives, exhaustives, implications, t, f);
  }

  function isValidFacts(m, facts = new Set()) {
    return isValidPartialFacts(
      m,
      m.guards.map((_, i) => i),
      facts,
    );
  }

  function constraintViolations(m, facts = new Set()) {
    const out = [];
    const exclusives = m.exclusives || [];
    const exhaustives = m.exhaustives || [];
    const implications = m.implications || [];
    const key = (arr) => arr.join(",");
    const exhKeys = new Set(exhaustives.map(key));
    const excKeys = new Set(exclusives.map(key));
    const seenOneOf = new Set();
    for (const group of exclusives) {
      const k = key(group);
      const count = group.filter((g) => facts.has(g)).length;
      if (exhKeys.has(k)) {
        seenOneOf.add(k);
        if (count !== 1) {
          out.push(`oneOf {${group.map((g) => m.guards[g]).join(", ")}} requires exactly 1 true (got ${count})`);
        }
      } else if (count > 1) {
        out.push(`exclusive {${group.map((g) => m.guards[g]).join(", ")}} allows at most 1 true (got ${count})`);
      }
    }
    for (const group of exhaustives) {
      const k = key(group);
      if (seenOneOf.has(k) || excKeys.has(k)) continue;
      if (!group.some((g) => facts.has(g))) {
        out.push(`exhaustive {${group.map((g) => m.guards[g]).join(", ")}} requires at least 1 true`);
      }
    }
    for (const [a, b] of implications) {
      if (facts.has(a) && !facts.has(b)) {
        out.push(`implies ${m.guards[a]}, ${m.guards[b]} violated (${m.guards[a]} is true while ${m.guards[b]} is false)`);
      }
    }
    return out;
  }

  root.FEFSMSim = { accepts, step, start, record, missed, isValidFacts, isValidPartialFacts, constraintViolations };
})(typeof window !== "undefined" ? window : globalThis);
