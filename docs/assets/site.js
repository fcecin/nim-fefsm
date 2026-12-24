// fefsm interactive documentation engine — built fresh for fluid desktop use.
// Reads generated site data from `window.FEFSM` (`data.js`) and executes exact
// machine transitions and guard constraints via `window.FEFSMSim` (`sim.js`).

(() => {
  "use strict";

  const D = window.FEFSM;
  const SIM = window.FEFSMSim;
  const SVG_NS = "http://www.w3.org/2000/svg";

  // ------------------------------------------------------------------ DOM utils

  function h(tag, attrs = {}, ...kids) {
    const el = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (v === false || v == null) continue;
      if (k === "class") el.className = v;
      else if (k.startsWith("on")) el.addEventListener(k.slice(2), v);
      else el.setAttribute(k, v === true ? "" : String(v));
    }
    for (const kid of kids.flat(Infinity)) {
      if (kid == null || kid === false) continue;
      el.append(kid instanceof Node ? kid : document.createTextNode(String(kid)));
    }
    return el;
  }

  function svgEl(tag, attrs = {}, ...kids) {
    const el = document.createElementNS(SVG_NS, tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (v != null && v !== false) el.setAttribute(k, String(v));
    }
    for (const kid of kids.flat(Infinity)) {
      if (kid == null || kid === false) continue;
      el.append(kid instanceof Node ? kid : document.createTextNode(String(kid)));
    }
    return el;
  }

  function machineOf(name) {
    const m = D.machines[name];
    if (!m) throw new Error("missing machine in data.js: " + name);
    return m;
  }

  function segControl(options, value, onchange) {
    const group = h("div", { class: "seg", role: "group" });
    const btns = options.map(([key, label]) =>
      h(
        "button",
        {
          type: "button",
          "aria-pressed": String(key === value),
          onclick: () => {
            btns.forEach((b, idx) => b.setAttribute("aria-pressed", String(options[idx][0] === key)));
            onchange(key);
          },
        },
        label,
      ),
    );
    group.append(...btns);
    return group;
  }

  function checkbox(label, checked, onchange, plain = false) {
    const inp = h("input", { type: "checkbox", onchange: () => onchange(inp.checked) });
    inp.checked = checked;
    return {
      el: h("label", { class: plain ? "chk plain-chk" : "chk" }, inp, label),
      input: inp,
    };
  }

  // --------------------------------------------------------- Code highlighting

  const KEYWORDS = new Set(
    (
      "machine private unchecked implement drive initial final ambient triggers group exclusive exhaustive oneOf implies " +
      "effects guards const let var type proc func template macro import from export include return if elif else " +
      "case of for while in notin is isnot and or not when block discard enum object ref tuple async await " +
      "nil true false echo guard effect activity after at afterGroup atGroup handoff hooks onStep onPause onResume onClose onDrop " +
      "onAbort onInvalidEvent onHandoffStall unhandled result raise try except finally doAssert test check"
    ).split(" "),
  );

  function rolesFor(machineNames) {
    const roles = new Map();
    for (const name of machineNames) {
      const m = D.machines[name];
      if (!m) continue;
      m.states.forEach((s) => roles.set(s, "state"));
      m.triggers.forEach((t) => roles.has(t) || roles.set(t, "trigger"));
      m.guards.forEach((g) => roles.has(g) || roles.set(g, "guard"));
      m.effects.forEach((e) => roles.has(e) || roles.set(e, "effect"));
    }
    return roles;
  }

  function tokenizeLine(text, roles) {
    const out = [];
    const rx =
      /(#.*$)|("(?:[^"\\]|\\.)*")|(\b\d+(?:\.\d+)?(?:\.[a-z]+)?\b)|(-->|--)|([A-Za-z_][A-Za-z0-9_]*)|([^\sA-Za-z0-9_"#]+)|(\s+)|([\s\S])/g;
    let m;
    while ((m = rx.exec(text))) {
      const [all, com, str, num, arrow, word, op, space] = m;
      if (com) out.push(h("span", { class: "tok-com" }, com));
      else if (str) out.push(h("span", { class: "tok-str" }, str));
      else if (num) out.push(h("span", { class: "tok-num" }, num));
      else if (arrow) out.push(h("span", { class: "tok-arrow" }, arrow));
      else if (word) {
        const role = roles.get(word);
        if (role) out.push(h("span", { class: "tok-" + role }, word));
        else if (KEYWORDS.has(word)) out.push(h("span", { class: "tok-key" }, word));
        else out.push(word);
      } else if (op) out.push(h("span", { class: "tok-op" }, op));
      else if (space) out.push(space);
      else out.push(all);
    }
    return out;
  }

  function renderCode(pre) {
    if (pre.dataset.rendered) return;
    pre.dataset.rendered = "1";
    const names = (pre.dataset.machine || "").split(/\s+/).filter(Boolean);
    const roles = rolesFor(names);
    const code = pre.querySelector("code") || pre;
    const raw = code.textContent.replace(/\n$/, "");
    const first = Number(pre.dataset.line || 0);
    code.textContent = "";
    raw.split("\n").forEach((line, i) => {
      const indent = line.length - line.trimStart().length;
      const span = h("span", { class: "line" }, tokenizeLine(line, roles), "\n");
      if (first) span.dataset.n = String(first + i);
      span.style.setProperty("--hang", String(Math.min(indent + 4, 18)));
      code.append(span);
    });
    if (first) pre.classList.add("numbered");
  }

  function makeCodeBlock(text, machines = "", first = 0) {
    const pre = h(
      "pre",
      { class: "code", "data-machine": machines || null, "data-line": first || null },
      h("code", {}, text),
    );
    renderCode(pre);
    return pre;
  }

  function makeDiffBlock(diffLines, machines = "") {
    const clean = diffLines.map((l) => l.slice(2)).join("\n");
    const pre = makeCodeBlock(clean, machines);
    pre.querySelectorAll(".line").forEach((el, i) => {
      if (diffLines[i]?.startsWith("+")) el.classList.add("added");
      else if (diffLines[i]?.startsWith("-")) el.classList.add("removed");
    });
    return pre;
  }

  // --------------------------------------------------------------- SVG Diagram

  function splitPieces(part, role) {
    const out = [];
    for (const piece of part.split(/([A-Za-z_][A-Za-z0-9_.#]*)/)) {
      if (piece) out.push([piece, /^[A-Za-z_]/.test(piece) ? role : "op"]);
    }
    return out;
  }

  function labelTokens(text) {
    const slash = text.indexOf(" / ");
    const head = slash >= 0 ? text.slice(0, slash) : text;
    const tail = slash >= 0 ? text.slice(slash + 3) : null;
    const bracket = head.indexOf("[");
    const trigs = bracket >= 0 ? head.slice(0, bracket) : head;
    const guards = bracket >= 0 ? head.slice(bracket) : null;
    const out = splitPieces(trigs, "trigger");
    if (guards) out.push(...splitPieces(guards, "guard"));
    if (tail != null) out.push([" / ", "op"], ...splitPieces(tail, "effect"));
    return out;
  }

  function appendColoredLine(textEl, lineText, tokens, idx) {
    let used = 0;
    while (used < lineText.length && idx < tokens.length) {
      const [piece, role] = tokens[idx];
      const take = piece.slice(0, lineText.length - used);
      textEl.append(svgEl("tspan", { class: "t-" + role }, take));
      used += take.length;
      if (take.length < piece.length) tokens[idx] = [piece.slice(take.length), role];
      else idx++;
    }
    return idx;
  }

  function arrowHeadPoints(tip, back, size = 7.5) {
    const dx = tip[0] - back[0];
    const dy = tip[1] - back[1];
    const len = Math.hypot(dx, dy) || 1;
    const ux = dx / len;
    const uy = dy / len;
    const bx = tip[0] - ux * size;
    const by = tip[1] - uy * size;
    const px = -uy * (size * 0.45);
    const py = ux * (size * 0.45);
    return `${tip[0].toFixed(1)},${tip[1].toFixed(1)} ${(bx + px).toFixed(1)},${(by + py).toFixed(1)} ${(bx - px).toFixed(1)},${(by - py).toFixed(1)}`;
  }

  class Diagram {
    constructor(name) {
      this.name = name;
      this.m = machineOf(name);
      this.L = D.layouts[name];
      if (!this.L) throw new Error("missing layout in data.js: " + name);
      this.nodeEls = new Map();
      this.edgeEls = [];
      this.rowEdge = new Map();
      this.groupEls = [];
      this.svg = this.build();
    }

    build() {
      const L = this.L;
      const pad = 14;
      const w = L.width + pad * 2;
      const hVal = L.height + pad * 2;
      const svg = svgEl("svg", {
        class: "dg",
        viewBox: `${-pad} ${-pad} ${w.toFixed(1)} ${hVal.toFixed(1)}`,
        width: Math.round(w),
        height: Math.round(hVal),
        role: "img",
        "aria-label": `State diagram of ${this.name}`,
      });

      // 1. Nested laminar groups (outer first, inner after)
      const groupLayer = svgEl("g", { class: "groups" });
      for (const r of L.groups || []) {
        const g = svgEl("g", { class: "group", "data-group-name": r.name });
        g.append(svgEl("rect", { class: "group-box", x: r.x, y: r.y, width: r.w, height: r.h, rx: 8 }));
        const lines = r.lines || [r.name];
        lines.forEach((line, i) => {
          g.append(
            svgEl(
              "text",
              {
                class: i === 0 ? "group-title" : "group-fx",
                x: r.x + 10,
                y: r.y + 15 + i * 13,
              },
              line,
            ),
          );
        });
        const mGroup = (this.m.groups || []).find((x) => x.name === r.name);
        this.groupEls.push({ el: g, states: new Set(mGroup ? mGroup.states : []) });
        groupLayer.append(g);
      }
      svg.append(groupLayer);

      // 2. Start arrow
      if (L.start) {
        const sg = svgEl("g", { class: "start-arrow" });
        sg.append(svgEl("circle", { class: "start-dot", cx: L.start.x, cy: L.start.y, r: 4 }));
        if (L.start.d) {
          sg.append(svgEl("path", { class: "edge-path", d: L.start.d }));
          if (L.start.tip && L.start.back) {
            sg.append(svgEl("polygon", { class: "edge-tip", points: arrowHeadPoints(L.start.tip, L.start.back) }));
          }
        }
        if (L.start.text && L.start.lp) {
          const t = svgEl("text", {
            class: "edge-label",
            x: L.start.lp[0],
            y: L.start.lp[1],
            "text-anchor": "middle",
          });
          t.append(svgEl("tspan", { class: "t-effect" }, L.start.text));
          sg.append(t);
        }
        svg.append(sg);
      }

      // 3. Edges
      const edgeGroup = svgEl("g", { class: "edges" });
      for (const e of L.edges || []) {
        const g = svgEl("g", { class: "edge" });
        g.append(svgEl("path", { class: "edge-path", d: e.d }));
        if (e.tip && e.back) {
          g.append(svgEl("polygon", { class: "edge-tip", points: arrowHeadPoints(e.tip, e.back) }));
        }
        if (e.label && e.lines && e.lines.length) {
          const rows = e.lines.map((rowLines) => rowLines.map((s) => s.trim()).filter(Boolean)).filter((r) => r.length);
          const totalLines = rows.reduce((n, rl) => n + rl.length, 0);
          const lh = 13.5;
          const totalH = totalLines * lh;
          const startY = e.label[1] - totalH / 2 + 10;
          let y = startY;
          for (const trimmed of rows) {
            const full = trimmed.join(" ");
            const toks = labelTokens(full);
            let idx = 0;
            for (let li = 0; li < trimmed.length; li++) {
              const ln = trimmed[li];
              if (li > 0 && idx < toks.length) {
                const [piece, role] = toks[idx];
                if (piece.startsWith(" ")) {
                  if (piece.length === 1) idx++;
                  else toks[idx] = [piece.slice(1), role];
                }
              }
              const t = svgEl("text", {
                class: "edge-label",
                x: e.label[0],
                y: y.toFixed(1),
                "text-anchor": "middle",
              });
              idx = appendColoredLine(t, ln, toks, idx);
              g.append(t);
              y += lh;
            }
          }
        }
        for (const rank of e.rows) {
          this.rowEdge.set(`${e.from}:${rank}`, g);
        }
        this.edgeEls.push({ el: g, data: e });
        edgeGroup.append(g);
      }
      svg.append(edgeGroup);

      // 4. State nodes
      const nodeGroup = svgEl("g", { class: "nodes" });
      const finals = new Set(this.m.final || []);
      this.internalEls = [];
      for (const [key, n] of Object.entries(L.nodes || {})) {
        const sIdx = Number(key);
        const g = svgEl("g", { class: "node", "data-state": sIdx });
        const x = n.x - n.w / 2;
        const y = n.y - n.h / 2;
        g.append(svgEl("rect", { x, y, width: n.w, height: n.h, rx: 7 }));
        if (finals.has(sIdx)) {
          g.append(svgEl("rect", { class: "final-ring", x: x + 3.5, y: y + 3.5, width: n.w - 7, height: n.h - 7, rx: 4.5 }));
        }
        const effLines = n.effects || [];
        const intRows = n.internal || [];
        const ambLine = n.ambient && n.ambient.length ? "ambient: " + n.ambient.join(", ") : "";
        const subCount = effLines.length + intRows.reduce((acc, r) => acc + r.lines.length, 0) + (ambLine ? 1 : 0);
        const headY = subCount ? y + 20 : n.y + 4.5;
        g.append(svgEl("text", { class: "node-name", x: n.x, y: headY, "text-anchor": "middle" }, this.m.states[sIdx]));
        if (subCount) {
          const sepY = y + 27;
          g.append(svgEl("line", { class: "node-sep", x1: x + 6, y1: sepY, x2: x + n.w - 6, y2: sepY }));
          let idx = 0;
          for (const ln of effLines) {
            g.append(svgEl("text", { class: "node-sub", x: n.x, y: sepY + 13 + idx * 13.5, "text-anchor": "middle" }, ln));
            idx++;
          }
          for (const r of intRows) {
            const ig = svgEl("g", { class: "internal-row" });
            for (const ln of r.lines) {
              ig.append(svgEl("text", { class: "node-sub", x: n.x, y: sepY + 13 + idx * 13.5, "text-anchor": "middle" }, ln));
              idx++;
            }
            g.append(ig);
            this.rowEdge.set(`${sIdx}:${r.rank}`, ig);
            this.internalEls.push(ig);
          }
          if (ambLine) {
            g.append(
              svgEl("text", { class: "node-sub node-ambient", x: n.x, y: sepY + 13 + idx * 13.5, "text-anchor": "middle" }, ambLine),
            );
          }
        }
        this.nodeEls.set(sIdx, g);
        nodeGroup.append(g);
      }
      svg.append(nodeGroup);
      return svg;
    }

    clear() {
      this.nodeEls.forEach((el) => el.classList.remove("now", "bad"));
      this.edgeEls.forEach(({ el }) => el.classList.remove("hot", "bad"));
      (this.internalEls || []).forEach((el) => el.classList.remove("hot", "bad"));
      this.groupEls.forEach(({ el }) => el.querySelector(".group-box")?.classList.remove("in-group"));
    }

    setState(sIdx) {
      this.nodeEls.forEach((el, k) => el.classList.toggle("now", k === sIdx));
      this.groupEls.forEach(({ el, states }) => {
        el.querySelector(".group-box")?.classList.toggle("in-group", states.has(sIdx));
      });
      const board = this.svg.parentElement;
      const n = this.L.nodes?.[sIdx];
      if (board && board.classList.contains("scrollable") && n && board.scrollWidth > board.clientWidth + 2) {
        const pad = 14;
        const scale = this.svg.clientWidth ? this.svg.clientWidth / (this.L.width + pad * 2) : 1;
        const cx = (n.x + pad) * scale;
        const halfW = (n.w * scale) / 2;
        if (cx - halfW < board.scrollLeft + 24 || cx + halfW > board.scrollLeft + board.clientWidth - 24) {
          board.scrollLeft = Math.max(0, cx - board.clientWidth / 2);
        }
      }
    }

    highlightEdge(from, rank, cls = "hot") {
      this.edgeEls.forEach(({ el }) => el.classList.remove(cls));
      (this.internalEls || []).forEach((el) => el.classList.remove(cls));
      const el = this.rowEdge.get(`${from}:${rank}`);
      if (el) el.classList.add(cls);
    }

    markCovered(firedMap) {
      for (const { el, data } of this.edgeEls) {
        const allHit = data.rows.every((rank) => {
          const row = this.m.rows[data.from][rank];
          const hit = firedMap.get(`${data.from}:${rank}`);
          return hit && row.triggers.every((t) => hit.has(t));
        });
        el.classList.toggle("covered", allHit);
      }
    }
  }

  function mountBoard(dg) {
    const board = h("div", { class: "board" }, dg.svg);
    if (dg.L.width > 980) board.classList.add("scrollable");
    return board;
  }

  // --------------------------------------------------------------- Code line sync

  function highlightLine(codePre, lineNum, cls = "hot") {
    if (!codePre) return;
    codePre.querySelectorAll(".line." + cls).forEach((el) => el.classList.remove(cls));
    if (lineNum > 0) {
      const target = codePre.querySelector(`.line[data-n="${lineNum}"]`);
      if (target) {
        target.classList.add(cls);
        if (codePre.scrollHeight > codePre.clientHeight + 2) {
          const top = target.getBoundingClientRect().top - codePre.getBoundingClientRect().top + codePre.scrollTop;
          const bottom = top + target.offsetHeight;
          if (top < codePre.scrollTop || bottom > codePre.scrollTop + codePre.clientHeight) {
            codePre.scrollTop = Math.max(0, top - Math.floor(codePre.clientHeight / 3));
          }
        }
      }
    }
  }

  // ------------------------------------------------------------------ Labs

  const labs = {};

  // 1. Interactive Stepper (supports callers/people, guards, guard constraints, hooks log)
  labs.stepper = (root) => {
    const name = root.dataset.machine;
    const m = machineOf(name);
    const stage = root.querySelector(".wb-stage") || root;
    const codePre = root.querySelector("pre.code");
    const dg = new Diagram(name);
    const board = mountBoard(dg);

    const showHooks = root.dataset.hooks === "1";
    const showConstraints = root.dataset.constraints === "1";
    const allowUnhandled = root.dataset.unhandled === "1";
    const ctxVar = root.dataset.ctx || "ctx";
    const evVar = root.dataset.event || "ev";

    // Optional people presets: "Bo: Ana:HasKey"
    const personGuards = new Set();
    const people = (root.dataset.people || "")
      .split(/\s+/)
      .filter(Boolean)
      .map((entry) => {
        const [pName, gStr] = entry.split(":");
        const gSet = new Set(
          (gStr || "")
            .split(",")
            .filter(Boolean)
            .map((gn) => {
              const idx = m.guards.indexOf(gn);
              if (idx < 0) throw new Error(`unknown guard "${gn}" in data-people for machine "${name}"`);
              personGuards.add(idx);
              return idx;
            }),
        );
        return { name: pName, facts: gSet };
      });

    let state = m.initial;
    let facts = new Set();
    let activePerson = people.length ? people[0] : null;
    if (activePerson) facts = new Set(activePerson.facts);
    else if (showConstraints && m.guards.length) {
      // Pick first valid assignment as default
      for (let mask = 0; mask < 1 << m.guards.length; mask++) {
        const s = new Set();
        m.guards.forEach((_, i) => {
          if (mask & (1 << i)) s.add(i);
        });
        if (SIM.isValidFacts(m, s)) {
          facts = s;
          break;
        }
      }
    }

    const trigRow = h("div", { class: "ctrl-row" });
    const guardRow = h("div", { class: "ctrl-row" });
    const constraintBar = showConstraints ? h("div", { class: "constraint-bar" }) : null;
    const stepList = h("ol", { class: "trace-list", "data-empty": "Click a trigger to step the machine." });
    const hookList = showHooks ? h("ol", { class: "trace-list", "data-empty": "Hook calls appear here on each step." }) : null;
    const stateBadge = h("span", { class: "pill pill-state" }, m.states[state]);

    const guardCheckboxes = new Map();

    function syncConstraintStatus() {
      if (!constraintBar) return true;
      const violations = SIM.constraintViolations(m, facts);
      const ok = violations.length === 0;
      constraintBar.classList.toggle("invalid", !ok);
      constraintBar.textContent = "";
      if (ok) {
        constraintBar.append(
          h("strong", {}, "Constraints satisfied:"),
          " ",
          `{${[...facts].map((g) => m.guards[g]).join(", ")}} is a valid guard assignment.`,
        );
      } else {
        constraintBar.append(
          h("strong", {}, "Full assignment violates constraints:"),
          " ",
          violations.join(" · "),
          " — debug builds raise AssertionDefect on steps whose evaluated guards conflict.",
        );
      }
      return ok;
    }

    function renderTriggers() {
      const hadFocus = trigRow.contains(document.activeElement);
      const focusLabel = hadFocus ? document.activeElement?.textContent : null;
      trigRow.textContent = "";
      trigRow.append(h("span", { class: "ctrl-label" }, "State"), stateBadge);
      const isFin = (m.final || []).includes(state);
      const local = new Set(m.localTriggers[state] || []);
      const ambient = new Set(m.ambient[state] || []);
      syncConstraintStatus();
      trigRow.append(h("span", { class: "ctrl-label", style: "margin-left:0.5rem" }, "Triggers"));
      if (isFin) {
        trigRow.append(h("span", { class: "pill pill-ok" }, "Final state"));
      }
      const list = allowUnhandled ? m.triggers.map((_, i) => i) : [...new Set([...local, ...ambient])];
      for (const tIdx of list) {
        const isLocal = local.has(tIdx);
        const isAmb = !isLocal && ambient.has(tIdx);
        const cls = isLocal ? "btn btn-trigger" : isAmb ? "btn btn-ambient" : "btn";
        const btn = h(
          "button",
          {
            type: "button",
            class: cls,
            disabled: !allowUnhandled && isFin,
            onclick: () => doStep(tIdx),
          },
          m.triggers[tIdx],
        );
        trigRow.append(btn);
      }
      trigRow.append(
        h("button", { type: "button", class: "btn btn-ghost", style: "margin-left:auto", onclick: reset }, "Reset"),
      );
      if (hadFocus) {
        const nextBtn =
          [...trigRow.querySelectorAll("button")].find((b) => b.textContent === focusLabel && !b.disabled) ||
          trigRow.querySelector("button:not(:disabled)");
        nextBtn?.focus({ preventScroll: true });
      }
    }

    function renderGuards() {
      if (!people.length && !m.guards.length) return;
      guardRow.textContent = "";
      let callerSeg = null;
      if (people.length) {
        guardRow.append(h("span", { class: "ctrl-label" }, "Caller"));
        callerSeg = segControl(
          people.map((p) => [p.name, p.name]),
          activePerson.name,
          (picked) => {
            activePerson = people.find((p) => p.name === picked);
            for (const gIdx of personGuards) {
              if (activePerson.facts.has(gIdx)) facts.add(gIdx);
              else facts.delete(gIdx);
            }
            guardCheckboxes.forEach((inp, gIdx) => (inp.checked = facts.has(gIdx)));
            renderTriggers();
          },
        );
        guardRow.append(callerSeg);
      }
      if (m.guards.length) {
        guardRow.append(h("span", { class: "ctrl-label" }, "Guards"));
        guardCheckboxes.clear();
        m.guards.forEach((gName, gIdx) => {
          const { el, input } = checkbox(gName, facts.has(gIdx), (on) => {
            if (on) facts.add(gIdx);
            else facts.delete(gIdx);
            if (callerSeg && personGuards.has(gIdx)) {
              const matched = people.find((p) =>
                [...personGuards].every((pg) => p.facts.has(pg) === facts.has(pg)),
              );
              activePerson = matched || null;
              callerSeg
                .querySelectorAll("button")
                .forEach((b) => b.setAttribute("aria-pressed", String(Boolean(activePerson && b.textContent === activePerson.name))));
            }
            renderTriggers();
          });
          guardCheckboxes.set(gIdx, input);
          guardRow.append(el);
        });
      }
      if (showConstraints && name === "checkout") {
        guardRow.append(h("span", { class: "ctrl-label", style: "margin-left:0.5rem" }, "Valid presets"));
        const presets = [
          ["Standard", ["Standard"]],
          ["Express", ["Express"]],
          ["Express + Vip", ["Express", "Vip"]],
        ];
        for (const [label, gs] of presets) {
          guardRow.append(
            h(
              "button",
              {
                type: "button",
                class: "btn",
                onclick: () => {
                  facts = new Set(gs.map((gn) => m.guards.indexOf(gn)).filter((i) => i >= 0));
                  guardCheckboxes.forEach((inp, gIdx) => (inp.checked = facts.has(gIdx)));
                  renderTriggers();
                },
              },
              label,
            ),
          );
        }
      }
    }

    function addTraceItem(r) {
      const chips = [];
      if (r.asked.length) chips.push(h("span", { class: "phase-chip ph-guard" }, "asked: " + r.asked.join(", ")));
      if (r.exits.length) chips.push(h("span", { class: "phase-chip" }, "exit: " + r.exits.join(", ")));
      if (r.during.length) chips.push(h("span", { class: "phase-chip" }, "fx: " + r.during.join(", ")));
      if (r.entries.length) chips.push(h("span", { class: "phase-chip" }, "enter: " + r.entries.join(", ")));
      const li = h(
        "li",
        { class: r.rank < 0 ? "trace-item is-unhandled" : "trace-item" },
        h("span", {}, r.print),
        ...chips,
      );
      stepList.append(li);
      stepList.scrollTop = stepList.scrollHeight;
    }

    function addHookLog(r) {
      if (!hookList) return;
      const calls = [];
      const whoSuffix = activePerson ? ` (${activePerson.name})` : "";
      for (const g of r.asked) {
        const holds = facts.has(m.guards.indexOf(g));
        calls.push(`holds(${ctxVar}, ${g}, ${evVar}${whoSuffix}) -> ${holds}`);
      }
      if (r.rank < 0) {
        calls.push(`unhandled(${ctxVar}, ${m.states[r.source]}, ${evVar}${whoSuffix})`);
      } else {
        for (const e of r.exits) calls.push(`runEffect(${ctxVar}, ${e})  # 2-arg lifecycle`);
        for (const e of r.during) calls.push(`runEffect(${ctxVar}, ${e}, ${evVar})  # 3-arg transition`);
        for (const e of r.entries) calls.push(`runEffect(${ctxVar}, ${e})  # 2-arg lifecycle`);
      }
      for (const c of calls) {
        hookList.append(h("li", { class: "trace-item" }, c));
      }
      hookList.scrollTop = hookList.scrollHeight;
    }

    function doStep(tIdx) {
      const r = SIM.step(m, state, tIdx, facts);
      const prev = state;
      if (showConstraints && r.constraintViolation) {
        dg.highlightEdge(-1, -1, "hot");
        highlightLine(codePre, 0, "hot");
        const li = h(
          "li",
          { class: "trace-item is-unhandled" },
          h("span", {}, `AssertionDefect on ${m.states[prev]} -- ${m.triggers[tIdx]}: evaluated guards violate declared constraints`),
          h("span", { class: "phase-chip ph-guard" }, "asked: " + r.asked.join(", ")),
        );
        stepList.append(li);
        stepList.scrollTop = stepList.scrollHeight;
        if (hookList) {
          const whoSuffix = activePerson ? ` (${activePerson.name})` : "";
          for (const g of r.asked) {
            const holds = facts.has(m.guards.indexOf(g));
            hookList.append(h("li", { class: "trace-item" }, `holds(${ctxVar}, ${g}, ${evVar}${whoSuffix}) -> ${holds}`));
          }
          hookList.append(h("li", { class: "trace-item is-unhandled" }, "raise AssertionDefect(\"guard constraints violated\")"));
          hookList.scrollTop = hookList.scrollHeight;
        }
        renderTriggers();
        return;
      }
      state = r.target;
      stateBadge.textContent = m.states[state];
      dg.setState(state);
      if (r.rank >= 0) {
        dg.highlightEdge(prev, r.rank, "hot");
        const line = m.rows[prev][r.rank]?.line || 0;
        highlightLine(codePre, line, "hot");
      } else {
        dg.highlightEdge(-1, -1, "hot");
        highlightLine(codePre, 0, "hot");
      }
      addTraceItem(r);
      addHookLog(r);
      renderTriggers();
    }

    function reset() {
      state = m.initial;
      stateBadge.textContent = m.states[state];
      dg.clear();
      dg.setState(state);
      highlightLine(codePre, 0, "hot");
      stepList.textContent = "";
      if (hookList) hookList.textContent = "";
      const st = SIM.start(m);
      if (st.effects.length) {
        stepList.append(h("li", { class: "trace-item" }, `start -> ${m.states[st.target]}`, h("span", { class: "phase-chip" }, st.effects.join(", "))));
      }
      renderTriggers();
    }

    const traceBoxes = [h("div", { class: "trace-box" }, h("h4", {}, "Step Trace"), stepList)];
    if (hookList) traceBoxes.push(h("div", { class: "trace-box" }, h("h4", {}, "Context Hook Calls"), hookList));

    stage.append(trigRow);
    if (people.length || m.guards.length) stage.append(guardRow);
    if (constraintBar) stage.append(constraintBar);
    stage.append(board, h("div", { class: "trace-panel" }, ...traceBoxes));

    renderGuards();
    reset();
  };

  // 2. Grouped arrow row expander
  labs.rows = (root) => {
    const m = machineOf(root.dataset.machine);
    const codePre = root.querySelector("pre.code");
    const stage = root.querySelector(".wb-stage");
    const out = root.querySelector(".rows-out");
    const dg = new Diagram(root.dataset.machine);
    stage.append(mountBoard(dg));

    const byLine = new Map();
    m.rows.forEach((rows, sIdx) => {
      rows.forEach((row, rank) => {
        if (!byLine.has(row.line)) byLine.set(row.line, []);
        byLine.get(row.line).push({ sIdx, rank, text: row.text });
      });
    });

    function selectLine(lineNum) {
      dg.clear();
      highlightLine(codePre, lineNum, "hot");
      const items = byLine.get(lineNum) || [];
      items.forEach(({ sIdx, rank }) => {
        const edge = dg.rowEdge.get(`${sIdx}:${rank}`);
        if (edge) edge.classList.add("hot");
      });
      out.textContent = "";
      out.append(
        h("strong", {}, `Line ${lineNum} expands to ${items.length} transition row${items.length === 1 ? "" : "s"}: `),
        ...items.map((x) => h("span", { class: "pill pill-state", style: "margin-right:0.35rem" }, x.text)),
      );
    }

    codePre.querySelectorAll(".line").forEach((el) => {
      const n = Number(el.dataset.n);
      if (byLine.has(n)) {
        el.classList.add("row");
        el.setAttribute("tabindex", "0");
        el.setAttribute("role", "button");
        el.addEventListener("click", () => selectLine(n));
        el.addEventListener("keydown", (ev) => {
          if (ev.key === "Enter" || ev.key === " ") {
            ev.preventDefault();
            selectLine(n);
          }
        });
      }
    });
    const pick = Number(root.dataset.pick);
    selectLine(byLine.has(pick) ? pick : [...byLine.keys()][0]);
  };

  // 3. Interactive Arrow Anatomy
  labs.anatomy = (root) => {
    const parts = [...root.querySelectorAll("[data-part]")];
    let pinned = null;
    let focused = null;
    const current = () => pinned ?? focused;
    const setLight = (name) => parts.forEach((el) => el.classList.toggle("on", name != null && el.dataset.part === name));
    parts.forEach((el) => {
      el.addEventListener("mouseenter", () => setLight(el.dataset.part));
      el.addEventListener("mouseleave", () => setLight(current()));
      el.addEventListener("focus", () => {
        focused = el.dataset.part;
        setLight(focused);
      });
      el.addEventListener("blur", () => {
        focused = null;
        setLight(current());
      });
      el.addEventListener("click", () => {
        if (pinned === el.dataset.part) {
          pinned = null;
          el.blur();
          focused = null;
        } else {
          pinned = el.dataset.part;
        }
        setLight(current());
      });
    });
  };

  // 4. Transition Contract Matrix
  labs.matrix = (root) => {
    const m = machineOf(root.dataset.machine);
    const wrap = root.querySelector(".wb-single") || root;
    const detail = h("div", { class: "matrix-detail" }, "Hover or click a cell to inspect all transition rules for that (state, trigger) pair.");
    const table = h("table", { class: "matrix-table" });
    const thead = h(
      "thead",
      {},
      h("tr", {}, h("th", {}, "State \\ Trigger"), ...m.triggers.map((t) => h("th", {}, t))),
    );
    const tbody = h("tbody");
    const finals = new Set(m.final || []);

    m.states.forEach((sName, sIdx) => {
      const tr = h("tr", {}, h("th", {}, finals.has(sIdx) ? `${sName} (final)` : sName));
      const local = new Set(m.localTriggers[sIdx] || []);
      const amb = new Set(m.ambient[sIdx] || []);
      m.triggers.forEach((tName, tIdx) => {
        const matching = (m.rows[sIdx] || []).filter((r) => r.triggers.includes(tIdx));
        const cls = local.has(tIdx) ? "cell-local" : amb.has(tIdx) ? "cell-ambient" : "cell-none";
        const targets = [...new Set(matching.map((r) => m.states[r.target]))];
        const summary = finals.has(sIdx)
          ? "—"
          : matching.length === 0
            ? "·"
            : targets.join(" / ") + (local.has(tIdx) ? "" : amb.has(tIdx) ? " (ambient)" : " (undeclared)");
        const td = h("td", { class: cls, tabindex: "0" }, summary);
        const explain = () => {
          tbody.querySelectorAll(".cell-hot").forEach((c) => c.classList.remove("cell-hot"));
          td.classList.add("cell-hot");
          const kind = finals.has(sIdx)
            ? "final state (accepts no events)"
            : local.has(tIdx)
              ? "local trigger"
              : amb.has(tIdx)
                ? "ambient interrupt"
                : "not accepted";
          detail.textContent = matching.length
            ? `${sName} × ${tName} [${kind}]: ${matching.map((r) => r.text).join("  |  ")}`
            : `${sName} × ${tName} [${kind}]`;
        };
        td.addEventListener("mouseenter", explain);
        td.addEventListener("focus", explain);
        td.addEventListener("click", explain);
        tr.append(td);
      });
      tbody.append(tr);
    });
    table.append(thead, tbody);
    wrap.append(h("div", { class: "matrix-wrap" }, table), detail);
  };

  // 5. Parameterized Configuration Explorer
  labs.configuration = (root) => {
    const codePre = root.querySelector("pre.code");
    const stage = root.querySelector(".wb-stage");
    const whenMap = JSON.parse(codePre.dataset.when || "{}");
    let cache = true;
    let retry = true;

    const ctrl = h("div", { class: "ctrl-row" });
    const status = h("span", { class: "pill pill-ok", style: "margin-left:auto" });
    const boardSlot = h("div");
    const diffSlot = h("div");

    function update() {
      const key =
        cache && retry ? "fetch-full" : cache ? "fetch-cache" : retry ? "fetch-retry" : "fetch-plain";
      const m = machineOf(key);
      codePre.querySelectorAll(".line").forEach((el) => {
        const n = Number(el.dataset.n);
        const dim = (!cache && (whenMap.cache || []).includes(n)) || (!retry && (whenMap.retry || []).includes(n));
        el.classList.toggle("dim", dim);
      });
      const dg = new Diagram(key);
      boardSlot.textContent = "";
      boardSlot.append(mountBoard(dg));
      dg.setState(m.initial);
      const rows = m.rows.reduce((n, r) => n + r.length, 0);
      status.textContent = `fetch(cache=${cache}, retry=${retry}): ${rows} transitions · ${m.findings.length} findings`;
      diffSlot.textContent = "";
      if (m.diff && m.diff.length) {
        diffSlot.append(h("div", { class: "trace-box" }, h("h4", {}, "Diff vs fetch(false, false)"), makeDiffBlock(m.diff, key)));
      }
    }

    const cChk = checkbox("cache", cache, (v) => ((cache = v), update()), true);
    const rChk = checkbox("retry", retry, (v) => ((retry = v), update()), true);
    ctrl.append(h("span", { class: "ctrl-label" }, "Flags"), cChk.el, rChk.el, status);
    stage.append(ctrl, boardSlot, diffSlot);
    update();
  };

  // 6. Real Chronos Driver Timeline
  labs.timeline = (root) => {
    const isBudget = root.hasAttribute("data-budget");
    const runs = D.driverRuns || [];
    const pickNames = isBudget
      ? ["one retry, no answer", "retries exhausted"]
      : ["slow answer, then fast", "fast answer", "pause and resume"];
    const available = pickNames.map((n) => runs.find((r) => r.name === n)).filter(Boolean);
    let current = available[0] || runs[0];
    let stepIdx = 0;

    const m = machineOf(root.dataset.machine);
    const dg = new Diagram(root.dataset.machine);
    const titleEl = root.querySelector(".wb-title strong");
    const ctrl = h("div", { class: "ctrl-row" });
    const listEl = h("ol", { class: "tl-events" });
    const board = mountBoard(dg);

    function syncVisual() {
      let st = m.initial;
      let lastFrom = -1;
      let lastRank = -1;
      for (let i = 0; i <= stepIdx && i < current.events.length; i++) {
        const text = current.events[i].text;
        if (text.includes(" --> ")) {
          const rank = m.rows[st].findIndex((r) => r.text === text);
          if (rank >= 0) {
            lastFrom = st;
            lastRank = rank;
            st = m.rows[st][rank].target;
          }
        }
      }
      dg.clear();
      dg.setState(st);
      if (lastRank >= 0) dg.highlightEdge(lastFrom, lastRank, "hot");
      const items = listEl.querySelectorAll("li");
      items.forEach((li, i) => li.classList.toggle("now", i === stepIdx));
      const curLi = items[stepIdx];
      if (curLi && listEl.scrollHeight > listEl.clientHeight + 2) {
        const top = curLi.getBoundingClientRect().top - listEl.getBoundingClientRect().top + listEl.scrollTop;
        const bottom = top + curLi.offsetHeight;
        if (top < listEl.scrollTop || bottom > listEl.scrollTop + listEl.clientHeight) {
          listEl.scrollTop = Math.max(0, top - Math.floor(listEl.clientHeight / 3));
        }
      }
    }

    function renderRun() {
      stepIdx = 0;
      if (!isBudget && titleEl && current?.name) {
        titleEl.textContent = current.name.charAt(0).toUpperCase() + current.name.slice(1);
      }
      listEl.textContent = "";
      current.events.forEach((ev, idx) => {
        const li = h(
          "li",
          {
            onclick: () => {
              stepIdx = idx;
              syncVisual();
            },
          },
          h("span", { class: "tl-time" }, ev.t.toFixed(1) + " ms"),
          h("span", {}, ev.text),
        );
        listEl.append(li);
      });
      syncVisual();
    }

    ctrl.append(
      h("span", { class: "ctrl-label" }, "Run"),
      segControl(
        available.map((r) => [r.name, r.name]),
        current.name,
        (name) => {
          current = available.find((r) => r.name === name);
          renderRun();
        },
      ),
      h("button", { type: "button", class: "btn", onclick: () => { stepIdx = Math.max(0, stepIdx - 1); syncVisual(); } }, "Prev"),
      h("button", { type: "button", class: "btn btn-trigger", onclick: () => { stepIdx = Math.min(current.events.length - 1, stepIdx + 1); syncVisual(); } }, "Next"),
    );

    root.append(
      h("div", { class: "wb-single", style: "padding-bottom:0" }, ctrl),
      h("div", { class: "timeline-body" }, listEl, board),
    );
    renderRun();
  };

  // 7. Static Verification 10-Mistake Lab
  labs.mistakes = (root) => {
    const meta = JSON.parse(root.querySelector('script[type="application/json"]').textContent);
    const items = [{ key: "none", label: "Clean (0 bugs)", machine: "door" }].concat(
      (D.mistakes || []).map((x) => ({
        key: x.key,
        label: meta[x.key]?.title || x.key,
        machine: x.machine,
      })),
    );
    let activeKey = "NoFallback";

    const pills = h("div", { class: "ctrl-row" });
    const about = h("p", { style: "margin:0.65rem 0; color:var(--ink-2); font-size:0.9rem;" });
    const diffArea = h("div");
    const findingsArea = h("div", { class: "finding-list" });
    const boardArea = h("div");

    const btns = items.map((item) =>
      h(
        "button",
        {
          type: "button",
          class: "btn",
          "aria-pressed": String(item.key === activeKey),
          onclick: () => {
            activeKey = item.key;
            btns.forEach((b, i) => b.setAttribute("aria-pressed", String(items[i].key === activeKey)));
            render();
          },
        },
        item.label,
      ),
    );
    pills.append(h("span", { class: "ctrl-label" }, "Inject"), ...btns);

    function render() {
      const item = items.find((x) => x.key === activeKey);
      const m = machineOf(item.machine);
      const info = meta[activeKey];
      about.textContent = typeof info === "string" ? info : info?.about || "";
      const dg = new Diagram(item.machine);
      boardArea.textContent = "";
      boardArea.append(mountBoard(dg));

      diffArea.textContent = "";
      if (m.diff && m.diff.length) {
        diffArea.append(h("div", { class: "trace-box" }, h("h4", {}, "Mutation Diff"), makeDiffBlock(m.diff, item.machine)));
      }

      findingsArea.textContent = "";
      if (!m.findings.length) {
        findingsArea.append(h("div", { class: "finding-item clean" }, "verify(door) -> 0 findings (valid)"));
      } else {
        m.findings.forEach((f, idx) => {
          const el = h("div", { class: "finding-item", tabindex: "0" }, `[${f.kind}] ${f.text}`);
          const showFinding = () => {
            dg.clear();
            const n = dg.nodeEls.get(f.state);
            if (n) n.classList.add("bad");
            if (f.rank >= 0) {
              const e = dg.rowEdge.get(`${f.state}:${f.rank}`);
              if (e) e.classList.add("bad");
            }
            for (const hop of f.path || []) {
              const e = dg.rowEdge.get(`${hop.from}:${hop.rank}`);
              if (e) e.classList.add("hot");
            }
          };
          el.addEventListener("mouseenter", showFinding);
          el.addEventListener("focus", showFinding);
          el.addEventListener("click", showFinding);
          el.addEventListener("keydown", (ev) => {
            if (ev.key === "Enter" || ev.key === " ") {
              ev.preventDefault();
              showFinding();
            }
          });
          if (idx === 0) showFinding();
          findingsArea.append(el);
        });
      }
    }

    root.append(
      h("div", { class: "wb-single" }, pills, about),
      h(
        "div",
        { class: "wb-split" },
        h("div", { class: "wb-pane wb-code" }, diffArea, h("div", { style: "margin-top:0.75rem" }, findingsArea)),
        h("div", { class: "wb-pane wb-stage" }, boardArea),
      ),
    );
    render();
  };

  // 8. Lockstep Equivalence Lab
  labs.equivalence = (root) => {
    const baseName = root.dataset.machine;
    const base = machineOf(baseName);
    const variantPres = [...root.querySelectorAll("pre.code[data-variant]")];
    const variants = variantPres.map((pre) => pre.dataset.variant);
    let activeVar = "paid";
    let sA = base.initial;
    let sB = machineOf(activeVar).initial;

    const ctrl = h("div", { class: "ctrl-row" });
    const verdict = h("div", { class: "constraint-bar" });
    const boardA = h("div");
    const boardB = h("div");
    const codeSlot = h("div");
    const log = h("ol", { class: "trace-list", "data-empty": "Click Coin or Push to step both machines in lockstep." });

    let dgA = new Diagram(baseName);
    let dgB = new Diagram(activeVar);

    function syncVerdict() {
      const diff = D.equivalence[activeVar];
      verdict.classList.toggle("invalid", diff != null);
      verdict.textContent = "";
      if (diff == null) {
        verdict.append(h("strong", {}, `equivalent(turnstile, ${activeVar}) -> true`), " (behaviorally identical)");
      } else {
        verdict.append(h("strong", {}, `equivalent(turnstile, ${activeVar}) -> false`), " · compare(...).message: ", diff);
      }
    }

    function selectVariant(v) {
      activeVar = v;
      const mB = machineOf(v);
      sA = base.initial;
      sB = mB.initial;
      dgA = new Diagram(baseName);
      dgB = new Diagram(v);
      dgA.setState(sA);
      dgB.setState(sB);
      boardA.textContent = "";
      boardA.append(mountBoard(dgA));
      boardB.textContent = "";
      boardB.append(mountBoard(dgB));
      variantPres.forEach((pre) => {
        const show = pre.dataset.variant === v;
        pre.hidden = !show;
        if (show) renderCode(pre);
      });
      log.textContent = "";
      const stA = SIM.start(base);
      const stB = SIM.start(mB);
      const sameStart = JSON.stringify([...stA.effects].sort()) === JSON.stringify([...stB.effects].sort());
      log.append(
        h(
          "li",
          { class: sameStart ? "trace-item" : "trace-item is-unhandled" },
          `start: turnstile -> ${base.states[stA.target]} {${stA.effects.join(", ")}}  vs  ${v} -> ${mB.states[stB.target]} {${stB.effects.join(", ")}}`,
        ),
      );
      syncVerdict();
    }

    function stepBoth(tName) {
      const mB = machineOf(activeVar);
      const tA = base.triggers.indexOf(tName);
      const tB = mB.triggers.indexOf(tName);
      const rA = SIM.step(base, sA, tA, new Set());
      const rB = SIM.step(mB, sB, tB, new Set());
      const pA = sA;
      const pB = sB;
      sA = rA.target;
      sB = rB.target;
      dgA.setState(sA);
      dgB.setState(sB);
      dgA.highlightEdge(pA, rA.rank, "hot");
      dgB.highlightEdge(pB, rB.rank, "hot");
      const sameFx = JSON.stringify([...rA.effects].sort()) === JSON.stringify([...rB.effects].sort()) && (rA.rank >= 0) === (rB.rank >= 0);
      log.append(
        h(
          "li",
          { class: sameFx ? "trace-item" : "trace-item is-unhandled" },
          `${tName}: turnstile -> ${base.states[sA]} {${rA.effects.join(", ")}}  vs  ${activeVar} -> ${mB.states[sB]} {${rB.effects.join(", ")}}`,
        ),
      );
      log.scrollTop = log.scrollHeight;
    }

    ctrl.append(
      h("span", { class: "ctrl-label" }, "Variant"),
      segControl(
        variants.map((v) => [v, v]),
        activeVar,
        selectVariant,
      ),
      h("span", { class: "ctrl-label", style: "margin-left:0.5rem" }, "Step Both"),
      ...base.triggers.map((t) => h("button", { type: "button", class: "btn btn-trigger", onclick: () => stepBoth(t) }, t)),
      h("button", { type: "button", class: "btn btn-ghost", style: "margin-left:auto", onclick: () => selectVariant(activeVar) }, "Reset"),
    );

    variantPres.forEach((pre) => codeSlot.append(pre));
    root.append(
      h("div", { class: "wb-single", style: "padding-bottom:0; display:flex; flex-direction:column; gap:0.65rem;" }, ctrl, verdict),
      h(
        "div",
        { class: "equiv-grid" },
        h("div", { class: "sub-card" }, h("div", { class: "sub-card-head" }, "Reference: turnstile"), boardA),
        h("div", { class: "sub-card" }, h("div", { class: "sub-card-head" }, "Candidate variant"), boardB, codeSlot),
      ),
      h("div", { class: "wb-foot" }, h("div", { class: "trace-box" }, h("h4", {}, "Lockstep Trace"), log)),
    );
    selectVariant(activeVar);
  };

  // 9. Coverage Tracker Lab
  labs.coverage = (root) => {
    const m = machineOf(root.dataset.machine);
    const stage = root.querySelector(".wb-stage");
    const codePre = root.querySelector("pre.code");
    const dg = new Diagram(root.dataset.machine);
    const board = mountBoard(dg);

    let state = m.initial;
    const facts = new Set([0]); // CanRetry = true initially
    const fired = new Map();

    const ctrl = h("div", { class: "ctrl-row" });
    const missedBox = h("ol", { class: "trace-list", "data-empty": "100% transition–trigger coverage achieved!" });
    const badge = h("span", { class: "pill pill-ok" });

    function refresh() {
      const hadFocus = ctrl.contains(document.activeElement);
      const focusLabel = hadFocus ? document.activeElement?.textContent : null;
      const misses = SIM.missed(m, fired);
      dg.markCovered(fired);
      badge.textContent = misses.length === 0 ? "100% covered" : `${misses.length} missed`;
      badge.className = misses.length === 0 ? "pill pill-ok" : "pill pill-finding";
      missedBox.textContent = "";
      for (const x of misses) {
        missedBox.append(h("li", { class: "trace-item" }, `${x.text} — missed {${x.triggers.join(", ")}}`));
      }
      ctrl.textContent = "";
      ctrl.append(h("span", { class: "ctrl-label" }, "State"), h("span", { class: "pill pill-state" }, m.states[state]));
      const local = new Set(m.localTriggers[state] || []);
      const amb = new Set(m.ambient[state] || []);
      for (const tIdx of new Set([...local, ...amb])) {
        ctrl.append(
          h(
            "button",
            {
              type: "button",
              class: local.has(tIdx) ? "btn btn-trigger" : "btn btn-ambient",
              onclick: () => {
                const prev = state;
                const r = SIM.step(m, state, tIdx, facts);
                SIM.record(fired, r);
                state = r.target;
                dg.setState(state);
                if (r.rank >= 0) {
                  dg.highlightEdge(prev, r.rank, "hot");
                  highlightLine(codePre, m.rows[prev][r.rank]?.line || 0, "hot");
                }
                refresh();
              },
            },
            m.triggers[tIdx],
          ),
        );
      }
      if (m.guards.length) {
        m.guards.forEach((gn, gi) => {
          ctrl.append(checkbox(gn, facts.has(gi), (on) => (on ? facts.add(gi) : facts.delete(gi))).el);
        });
      }
      ctrl.append(
        badge,
        h(
          "button",
          {
            type: "button",
            class: "btn btn-ghost",
            style: "margin-left:auto",
            onclick: () => {
              state = m.initial;
              dg.clear();
              dg.setState(state);
              highlightLine(codePre, 0, "hot");
              refresh();
            },
          },
          "Reset state",
        ),
        h(
          "button",
          {
            type: "button",
            class: "btn btn-ghost",
            onclick: () => {
              fired.clear();
              state = m.initial;
              dg.clear();
              dg.setState(state);
              highlightLine(codePre, 0, "hot");
              refresh();
            },
          },
          "Clear coverage",
        ),
      );
      if (hadFocus) {
        const nextBtn =
          [...ctrl.querySelectorAll("button")].find((b) => b.textContent === focusLabel && !b.disabled) ||
          ctrl.querySelector("button:not(:disabled)");
        nextBtn?.focus();
      }
    }

    dg.setState(state);
    stage.append(ctrl, board, h("div", { class: "trace-box" }, h("h4", {}, "Uncovered Transition–Trigger Pairs"), missedBox));
    refresh();
  };

  // 10. Multi-Machine Composition Workbench (client × worker -> compose-product)
  labs.composition = (root) => {
    const prod = machineOf("compose-product");
    const cli = machineOf("compose-client");
    const wrk = machineOf("compose-worker");
    const info = D.composeDemo || { wires: [], liveCached: [], liveUncached: [] };

    const dgProd = new Diagram("compose-product");
    const dgCli = new Diagram("compose-client");
    const dgWrk = new Diagram("compose-worker");

    let pState = prod.initial;
    const facts = new Set([0]); // worker.Cached = true initially

    const wireBar = h(
      "div",
      { class: "wire-bar" },
      h("span", { class: "ctrl-label" }, "Circuit Wires"),
      ...info.wires.map((w) =>
        h("span", { class: "wire-chip" }, h("span", { class: "tok-effect" }, w.from), " → ", h("span", { class: "tok-trigger" }, w.to)),
      ),
      h("span", { class: "pill pill-ok", style: "margin-left:auto" }, "compose: 0 findings · verify(toModel(product)): 0 findings"),
    );

    const ctrl = h("div", { class: "ctrl-row" });
    const trace = h("ol", { class: "trace-list", "data-empty": "Trigger client.Submit to observe the full FIFO cascade." });

    function parsePartStates(label) {
      const inner = label.replace(/^\(|\)$/g, "").split(",").map((s) => s.trim());
      return [cli.states.indexOf(inner[0]), wrk.states.indexOf(inner[1])];
    }

    function syncParts() {
      const [cIdx, wIdx] = parsePartStates(prod.states[pState]);
      dgProd.setState(pState);
      if (cIdx >= 0) dgCli.setState(cIdx);
      if (wIdx >= 0) dgWrk.setState(wIdx);
    }

    function refresh() {
      const hadFocus = ctrl.contains(document.activeElement);
      const focusLabel = hadFocus ? document.activeElement?.textContent : null;
      syncParts();
      ctrl.textContent = "";
      ctrl.append(h("span", { class: "ctrl-label" }, "Product State"), h("span", { class: "pill pill-state" }, prod.states[pState]));
      const isFin = (prod.final || []).includes(pState);
      const accepted = new Set([...(prod.localTriggers[pState] || []), ...(prod.ambient[pState] || [])]);
      if (isFin) ctrl.append(h("span", { class: "pill pill-ok" }, "All parts final"));
      for (const tIdx of accepted) {
        ctrl.append(
          h(
            "button",
            {
              type: "button",
              class: "btn btn-trigger",
              disabled: isFin,
              onclick: () => {
                const prev = pState;
                const r = SIM.step(prod, pState, tIdx, facts);
                pState = r.target;
                dgProd.highlightEdge(prev, r.rank, "hot");
                const items = [
                  r.print,
                  h("span", { class: "phase-chip" }, "product fx: {" + r.effects.join(", ") + "}"),
                ];
                if (D.composeDemo) {
                  const trigName = prod.triggers[tIdx];
                  if (trigName === "client.Submit") {
                    const live = facts.has(0) ? D.composeDemo.liveCached : D.composeDemo.liveUncached.slice(0, 2);
                    items.push(h("span", { class: "phase-chip" }, "live FIFO: " + live.join(" → ")));
                  } else if (trigName === "worker.Complete") {
                    const live = D.composeDemo.liveUncached.slice(2);
                    items.push(h("span", { class: "phase-chip" }, "live FIFO: " + live.join(" → ")));
                  }
                }
                trace.append(h("li", { class: "trace-item" }, ...items));
                trace.scrollTop = trace.scrollHeight;
                refresh();
              },
            },
            prod.triggers[tIdx],
          ),
        );
      }
      prod.guards.forEach((gn, gi) => {
        ctrl.append(checkbox(gn, facts.has(gi), (on) => (on ? facts.add(gi) : facts.delete(gi))).el);
      });
      ctrl.append(
        h(
          "button",
          {
            type: "button",
            class: "btn btn-ghost",
            style: "margin-left:auto",
            onclick: () => {
              pState = prod.initial;
              dgProd.clear();
              dgCli.clear();
              dgWrk.clear();
              trace.textContent = "";
              refresh();
            },
          },
          "Reset",
        ),
      );
      if (hadFocus) {
        const nextBtn =
          [...ctrl.querySelectorAll("button")].find((b) => b.textContent === focusLabel && !b.disabled) ||
          ctrl.querySelector("button:not(:disabled)");
        nextBtn?.focus();
      }
    }

    root.append(
      wireBar,
      h("div", { class: "wb-single", style: "padding-bottom:0" }, ctrl),
      h(
        "div",
        { class: "comp-grid" },
        h("div", { class: "sub-card" }, h("div", { class: "sub-card-head" }, "Part 0: client"), mountBoard(dgCli)),
        h("div", { class: "sub-card" }, h("div", { class: "sub-card-head" }, "Part 1: worker"), mountBoard(dgWrk)),
        h("div", { class: "sub-card comp-product" }, h("div", { class: "sub-card-head" }, "Composed Product (client × worker)"), mountBoard(dgProd)),
      ),
      h("div", { class: "wb-foot" }, h("div", { class: "trace-box" }, h("h4", {}, "Cascade Execution Trace"), trace)),
    );
    refresh();
  };

  // 11. 26-Configuration Delivery Explorer
  labs.configurations = (root) => {
    const configs = D.prConfigs || [];
    let level = "None";
    const transports = new Set(["Relay", "Lightpush"]);
    let resend = true;

    const status = h("div", { class: "matrix-detail" });
    const boardSlot = h("div", { style: "margin-top:0.75rem" });

    function show() {
      const names = ["Relay", "Lightpush", "Mix"].filter((t) => transports.has(t));
      const cfg = configs.find((c) => c.level === level && c.resend === resend && c.transports.join("+") === names.join("+"));
      boardSlot.textContent = "";
      if (!cfg) {
        status.textContent = names.length
          ? `Unsupported combination: deliveryMachine(${level}, {${names.join(", ")}}, resend = ${resend}) is refused cleanly.`
          : `Select at least one transport to inspect a supported configuration.`;
        return;
      }
      const m = machineOf(cfg.name);
      const dg = new Diagram(cfg.name);
      boardSlot.append(mountBoard(dg));
      dg.setState(m.initial);
      const edges = m.rows.reduce((n, r) => n + r.length, 0);
      status.textContent = `deliveryMachine(${level}, {${names.join(", ")}}, resend = ${resend}) — ${Object.keys(D.layouts[cfg.name].nodes).length} states, ${edges} transitions, ${m.findings.length} findings (${configs.length} valid configurations total).`;
    }

    const ctrl = h(
      "div",
      { class: "ctrl-row" },
      h("span", { class: "ctrl-label" }, "Anonymity"),
      segControl([["None", "None"], ["Preferred", "Preferred"], ["Required", "Required"]], level, (v) => ((level = v), show())),
      h("span", { class: "ctrl-label", style: "margin-left:0.5rem" }, "Transports"),
      ...["Relay", "Lightpush", "Mix"].map(
        (t) => checkbox(t, transports.has(t), (on) => ((on ? transports.add(t) : transports.delete(t)), show()), true).el,
      ),
      checkbox("resend", resend, (on) => ((resend = on), show()), true).el,
    );

    root.append(h("div", { class: "wb-single" }, ctrl, status, boardSlot));
    show();
  };

  // 12. Output Views Lab (SVG, Print, Mermaid, DOT)
  labs.views = (root) => {
    const name = root.dataset.machine;
    const m = machineOf(name);
    let view = "svg";
    const slot = h("div", { style: "margin-top:0.75rem" });

    function render() {
      slot.textContent = "";
      if (view === "svg") {
        const dg = new Diagram(name);
        slot.append(mountBoard(dg));
        dg.setState(m.initial);
      } else if (view === "print") {
        slot.append(makeCodeBlock(m.print || "", name));
      } else if (view === "mermaid") {
        slot.append(
          h(
            "div",
            { class: "two-col" },
            makeCodeBlock(m.mermaidNoAmbient || m.mermaid || "", ""),
            h("img", { class: "views-img", src: "assets/fetch-full-mermaid.svg", alt: "Mermaid diagram of fetch" }),
          ),
        );
      } else if (view === "dot") {
        slot.append(
          h(
            "div",
            { class: "two-col" },
            makeCodeBlock(m.dot || "", ""),
            h("img", { class: "views-img", src: "assets/fetch-full-dot.svg", alt: "Graphviz DOT diagram of fetch" }),
          ),
        );
      }
    }

    const ctrl = h(
      "div",
      { class: "ctrl-row" },
      h("span", { class: "ctrl-label" }, "Format"),
      segControl(
        [
          ["svg", "Interactive SVG"],
          ["print", "Arrow text ($m)"],
          ["mermaid", "Mermaid"],
          ["dot", "Graphviz DOT"],
        ],
        view,
        (v) => ((view = v), render()),
      ),
    );
    root.append(h("div", { class: "wb-single" }, ctrl, slot));
    render();
  };

  // 13. API Reference Index (from `nim jsondoc`)
  function apiIds(moduleName, entries) {
    const seen = new Map();
    return entries.map((e) => {
      const slug = e.name.replace(/[^A-Za-z0-9]/g, (c) => "_" + c.charCodeAt(0).toString(16));
      const k = (seen.get(slug) || 0) + 1;
      seen.set(slug, k);
      return `api-${moduleName}-${slug}` + (k > 1 ? `-${k}` : "");
    });
  }

  labs.reference = (root) => {
    const filter = h("input", {
      id: "api-filter",
      class: "api-filter",
      type: "search",
      placeholder: "Filter symbols by name or signature…",
      "aria-label": "Filter API symbols",
    });
    const pills = h(
      "div",
      { class: "api-pills" },
      ...Object.keys(D.api || {}).map((mod) => h("a", { href: `#reference/api-${mod}` }, `fefsm/${mod}`)),
    );
    const body = h("div", { class: "api-body" });

    function render() {
      const q = filter.value.trim().toLowerCase().replace(/\s+/g, " ");
      body.textContent = "";
      for (const [mod, info] of Object.entries(D.api || {})) {
        const ids = apiIds(mod, info.entries);
        const matched = info.entries
          .map((e, i) => [e, ids[i]])
          .filter(([e]) => {
            if (!q) return true;
            const normCode = e.code.replace(/\s+/g, " ").replace(/\[\s+/g, "[").toLowerCase();
            return e.name.toLowerCase().includes(q) || normCode.includes(q);
          });
        if (!matched.length) continue;
        const sec = h("section", { class: "api-module" }, h("h3", { id: `api-${mod}` }, `fefsm/${mod}`));
        if (info.doc && !q) {
          const doc = h("div", { class: "api-doc" });
          doc.innerHTML = info.doc;
          doc.querySelectorAll('a.toc-backref[href^="#"]').forEach((a) => {
            const slug = a.getAttribute("href").slice(1);
            const scoped = `api-${mod}-${slug}`;
            a.id = scoped;
            a.setAttribute("href", `#reference/${scoped}`);
          });
          sec.append(doc);
        }
        for (const [e, id] of matched) {
          const card = h("div", { class: "api-entry", id }, makeCodeBlock(e.code, ""));
          if (e.doc) {
            const doc = h("div", { class: "api-doc" });
            doc.innerHTML = e.doc;
            card.append(doc);
          }
          card.append(h("p", { class: "api-where" }, `${e.file} · line ${e.line}`));
          sec.append(card);
        }
        body.append(sec);
      }
    }

    filter.addEventListener("input", render);
    root.closest(".page")?.addEventListener("reveal", () => {
      if (filter.value) {
        filter.value = "";
        render();
      }
    });
    root.append(h("div", { class: "api-toolbar" }, filter, pills), body);
    render();
  };

  // ------------------------------------------------ Macro expansions & messages

  function mountExpansion(details) {
    const key = details.dataset.expansion;
    const text = D.expansions?.[key];
    if (text == null) throw new Error("missing expansion in data.js: " + key);
    details.append(makeCodeBlock(text, details.dataset.machine || ""));
  }

  function mountMessages(root) {
    for (const key of root.dataset.messages.split(/\s+/).filter(Boolean)) {
      const msg = D.messages?.[key];
      if (!msg) throw new Error("missing message in data.js: " + key);
      const errLine = Number((msg.message.match(/\((\d+),\s*\d+\)/) || [])[1] || 0);
      const pre = makeCodeBlock(msg.code, "turnstile", 1);
      highlightLine(pre, errLine, "bad");
      const out = h(
        "div",
        { class: "output" },
        h("span", { class: "caption" }, `nim check ${msg.file}`),
        h("div", { class: "mono", style: "padding:0.75rem 0.9rem; font-size:0.8rem; white-space:pre-wrap; color:var(--finding);" }, msg.message),
      );
      root.append(h("div", { class: "msg-pair" }, pre, out));
    }
  }

  // ------------------------------------------------------- Navigation & Routing

  const pages = [...document.querySelectorAll(".page")];
  const pageRoute = (p) => p.id.slice("page-".length);
  const railLinks = [...document.querySelectorAll(".rail-list a")];
  const pillarLinks = [...document.querySelectorAll(".pillar-tabs a")];
  const initialized = new Set();

  function initPage(page) {
    if (initialized.has(page.id)) return;
    initialized.add(page.id);
    page.querySelectorAll("pre.code:not([data-variant])").forEach(renderCode);
    page.querySelectorAll("details[data-expansion]").forEach(mountExpansion);
    page.querySelectorAll(".messages[data-messages]").forEach(mountMessages);
    page.querySelectorAll("[data-lab]").forEach((root) => {
      const fn = labs[root.dataset.lab];
      if (!fn) throw new Error("unknown lab: " + root.dataset.lab);
      fn(root);
    });
  }

  function buildPager(idx) {
    const nav = h("nav", { class: "pager", "aria-label": "Previous and next sections" });
    const prev = pages[idx - 1];
    const next = pages[idx + 1];
    if (prev) nav.append(h("a", { href: "#" + pageRoute(prev) }, h("small", {}, "Previous"), h("strong", {}, prev.dataset.title)));
    if (next) nav.append(h("a", { class: "next", href: "#" + pageRoute(next) }, h("small", {}, "Next"), h("strong", {}, next.dataset.title)));
    return nav;
  }

  function focusMain() {
    const main = document.getElementById("main");
    if (!main) return;
    if (!main.hasAttribute("tabindex")) main.setAttribute("tabindex", "-1");
    main.focus({ preventScroll: true });
    main.scrollIntoView();
  }

  document.querySelector(".skip-link")?.addEventListener("click", (ev) => {
    ev.preventDefault();
    focusMain();
  });

  function route() {
    const raw = location.hash.replace(/^#/, "");
    if (raw === "main" && pages.some((p) => p.classList.contains("shown"))) {
      focusMain();
      return;
    }
    const [slug, anchor] = raw === "main" ? ["", ""] : raw.split("/");
    let idx = pages.findIndex((p) => pageRoute(p) === slug);
    if (idx < 0) idx = 0;
    const page = pages[idx];
    const r = pageRoute(page);

    pages.forEach((p) => p.classList.toggle("shown", p === page));
    railLinks.forEach((a) => {
      if (a.getAttribute("href") === "#" + r) a.setAttribute("aria-current", "page");
      else a.removeAttribute("aria-current");
    });
    const grp = page.dataset.group;
    pillarLinks.forEach((a) => a.classList.toggle("active", a.dataset.group === grp));

    if (!page.querySelector(".pager")) page.append(buildPager(idx));
    document.title = `${page.dataset.title} · fefsm`;
    initPage(page);

    if (raw === "main") {
      focusMain();
      return;
    }

    if (anchor) {
      let target = page.querySelector("#" + CSS.escape(anchor));
      if (!target) {
        page.dispatchEvent(new CustomEvent("reveal", { detail: anchor }));
        target = page.querySelector("#" + CSS.escape(anchor));
      }
      if (target) {
        for (let el = target; el; el = el.parentElement) {
          if (el.tagName === "DETAILS") el.open = true;
        }
        target.scrollIntoView();
        return;
      }
    }
    window.scrollTo(0, 0);
  }

  window.addEventListener("hashchange", route);
  document.addEventListener("click", (ev) => {
    if (ev.button !== 0 || ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
    const a = ev.target?.closest?.('a[href^="#"]');
    if (!a || a.classList.contains("skip-link")) return;
    const href = a.getAttribute("href");
    if (href && href === location.hash) {
      ev.preventDefault();
      route();
    }
  });

  // ------------------------------------------------ Rail toggle & Theme switch

  const shell = document.getElementById("shell");
  const railEl = shell?.querySelector(".rail");
  const railBtn = document.getElementById("rail-toggle");
  // `rail-collapsed` hides the rail in a wide window and shows it at 900 px or
  // less (see `site.css`), so the state comes from what the browser shows.
  function syncRailState() {
    if (!railBtn || !railEl) return;
    railBtn.setAttribute(
      "aria-expanded",
      String(getComputedStyle(railEl).display !== "none"),
    );
  }
  railBtn?.addEventListener("click", () => {
    shell.classList.toggle("rail-collapsed");
    syncRailState();
  });
  window.matchMedia("(max-width: 900px)").addEventListener("change", syncRailState);
  syncRailState();

  const themeBtn = document.getElementById("theme-toggle");
  function applyTheme(mode) {
    if (mode === "dark") document.documentElement.setAttribute("data-theme", "dark");
    else document.documentElement.removeAttribute("data-theme");
    const lbl = themeBtn?.querySelector(".theme-label");
    if (lbl) lbl.textContent = mode === "dark" ? "Light" : "Dark";
    try {
      localStorage.setItem("fefsm-theme", mode);
    } catch (_) {}
  }

  let savedTheme = "light";
  try {
    savedTheme = localStorage.getItem("fefsm-theme") || "light";
  } catch (_) {}
  applyTheme(savedTheme);
  themeBtn?.addEventListener("click", () => {
    const isDark = document.documentElement.getAttribute("data-theme") === "dark";
    applyTheme(isDark ? "light" : "dark");
  });

  // ------------------------------------------------------- Ctrl+K Command Modal

  const modal = document.getElementById("cmd-modal");
  const cmdInput = document.getElementById("cmd-input");
  const cmdResults = document.getElementById("cmd-results");
  const searchOpen = document.getElementById("search-open");

  const searchIndex = [];
  for (const p of pages) {
    const r = pageRoute(p);
    searchIndex.push({ title: p.dataset.title, where: "Page", href: "#" + r });
    p.querySelectorAll("h2[id]").forEach((h2) => {
      searchIndex.push({ title: h2.textContent.trim(), where: p.dataset.title, href: `#${r}/${h2.id}` });
    });
  }
  for (const [mod, info] of Object.entries(D.api || {})) {
    const ids = apiIds(mod, info.entries);
    const seen = new Set();
    info.entries.forEach((e, i) => {
      if (seen.has(e.name)) return;
      seen.add(e.name);
      searchIndex.push({ title: e.name, where: `fefsm/${mod}`, href: `#reference/${ids[i]}` });
    });
  }

  let selIdx = 0;
  let currentMatches = [];
  let prevFocus = null;
  let backdropDown = false;

  const MAX_CMD_RESULTS = 40;

  function rankMatches(q) {
    if (!q) return searchIndex;
    const scored = [];
    searchIndex.forEach((item, order) => {
      const t = item.title.toLowerCase();
      const plain = t.replace(/^`+|`+$/g, "");
      const w = item.where.toLowerCase();
      let rank = -1;
      if (t === q || plain === q) rank = 0;
      else if (t.startsWith(q) || plain.startsWith(q)) rank = 1;
      else if (t.includes(q) || plain.includes(q)) rank = 2;
      else if (w.includes(q)) rank = 3;
      if (rank >= 0) scored.push({ item, rank, order });
    });
    scored.sort((a, b) => a.rank - b.rank || a.order - b.order);
    return scored.map((x) => x.item);
  }

  function renderCmdResults() {
    const q = cmdInput.value.trim().toLowerCase();
    const allMatches = rankMatches(q);
    currentMatches = allMatches.slice(0, MAX_CMD_RESULTS);
    selIdx = 0;
    cmdResults.textContent = "";
    cmdResults.scrollTop = 0;
    currentMatches.forEach((item, idx) => {
      const a = h(
        "a",
        {
          href: item.href,
          class: idx === 0 ? "sel" : null,
          onclick: () => closeModal(false),
        },
        h("span", {}, item.title),
        h("small", {}, item.where),
      );
      cmdResults.append(h("li", {}, a));
    });
    if (allMatches.length > MAX_CMD_RESULTS) {
      cmdResults.append(
        h(
          "li",
          { style: "padding:0.45rem 0.75rem;color:var(--ink-3);font-size:0.78rem" },
          `+${allMatches.length - MAX_CMD_RESULTS} more — keep typing to narrow`,
        ),
      );
    }
  }

  function openModal() {
    prevFocus = document.activeElement instanceof HTMLElement ? document.activeElement : null;
    modal.hidden = false;
    cmdInput.value = "";
    renderCmdResults();
    cmdInput.focus();
  }

  function closeModal(restoreFocus = true) {
    modal.hidden = true;
    if (restoreFocus && prevFocus && document.contains(prevFocus)) {
      prevFocus.focus({ preventScroll: true });
    }
    prevFocus = null;
  }

  function syncCmdSelection() {
    const links = cmdResults.querySelectorAll("a");
    links.forEach((a, i) => a.classList.toggle("sel", i === selIdx));
    links[selIdx]?.scrollIntoView({ block: "nearest" });
  }

  searchOpen?.addEventListener("click", openModal);
  modal?.addEventListener("mousedown", (ev) => {
    backdropDown = ev.target === modal;
  });
  modal?.addEventListener("click", (ev) => {
    if (backdropDown && ev.target === modal) closeModal();
    backdropDown = false;
  });
  cmdInput?.addEventListener("input", renderCmdResults);
  cmdInput?.addEventListener("keydown", (ev) => {
    if (ev.key === "Escape") {
      ev.preventDefault();
      closeModal();
    } else if (ev.key === "ArrowDown" && currentMatches.length) {
      ev.preventDefault();
      selIdx = (selIdx + 1) % currentMatches.length;
      syncCmdSelection();
    } else if (ev.key === "ArrowUp" && currentMatches.length) {
      ev.preventDefault();
      selIdx = (selIdx - 1 + currentMatches.length) % currentMatches.length;
      syncCmdSelection();
    } else if (ev.key === "Enter" && currentMatches[selIdx]) {
      ev.preventDefault();
      const targetHref = currentMatches[selIdx].href;
      closeModal(false);
      if (location.hash === targetHref) route();
      else location.hash = targetHref;
    }
  });

  document.addEventListener("keydown", (ev) => {
    if ((ev.ctrlKey || ev.metaKey) && (ev.key.toLowerCase() === "k" || ev.code === "KeyK")) {
      ev.preventDefault();
      if (modal.hidden) openModal();
      else closeModal();
    } else if (ev.key === "Escape" && !modal.hidden) {
      closeModal();
    } else if (ev.key === "Tab" && !modal.hidden) {
      const focusables = [...modal.querySelectorAll('input:not([disabled]), a[href], button:not([disabled]), [tabindex]:not([tabindex="-1"])')];
      if (!focusables.length) return;
      const first = focusables[0];
      const last = focusables[focusables.length - 1];
      if (!modal.contains(document.activeElement)) {
        ev.preventDefault();
        (ev.shiftKey ? last : first).focus();
      } else if (ev.shiftKey && document.activeElement === first) {
        ev.preventDefault();
        last.focus();
      } else if (!ev.shiftKey && document.activeElement === last) {
        ev.preventDefault();
        first.focus();
      }
    }
  });

  route();
})();
