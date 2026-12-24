// Automated headless Chrome browser audit for the fefsm documentation site.
// Verifies across desktop fluid widths (1920x1080, 1440x900, 1200x850, 1024x768):
//   * Zero page-level horizontal overflow; fluid workspace expansion with viewport width
//   * Zero duplicate HTML IDs and zero collisions between page routes and element IDs
//   * Every internal `#page` and `#page/anchor` link resolves to an existing element
//   * Zero uncaught JS exceptions or console errors across every page & interactive lab
//   * Zero split words in the first column of spec tables
//   * Optional `SHOT_DIR=/abs/path` captures PNG screenshots of key pages for visual review

import { spawn, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import http from "node:http";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const docsRoot = path.resolve(here, "..");
const MIME = {
  ".html": "text/html; charset=utf-8",
  ".js": "application/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".png": "image/png",
  ".json": "application/json",
};

function startServer() {
  return new Promise((resolve) => {
    const server = http.createServer((req, res) => {
      const urlPath = decodeURIComponent((req.url || "/").split("?")[0]);
      const rel = urlPath === "/" ? "index.html" : urlPath.replace(/^\/+/, "");
      const file = path.resolve(docsRoot, rel);
      if (!file.startsWith(docsRoot + path.sep) || !existsSync(file)) {
        res.writeHead(404);
        res.end("Not found");
        return;
      }
      const ext = path.extname(file);
      res.writeHead(200, { "Content-Type": MIME[ext] || "application/octet-stream" });
      res.end(readFileSync(file));
    });
    server.listen(0, "127.0.0.1", () => {
      const addr = server.address();
      resolve({ server, url: `http://127.0.0.1:${addr.port}/index.html` });
    });
  });
}
const SIZES = [
  [1920, 1080],
  [1440, 900],
  [1200, 850],
  [1024, 768],
  [768, 1024],
  [375, 812],
];

function browser() {
  if (process.env.CHROME) {
    if (spawnSync(process.env.CHROME, ["--version"], { stdio: "ignore" }).status === 0) return process.env.CHROME;
    console.log(`CHROME is ${process.env.CHROME}, and that program does not run`);
    process.exit(1);
  }
  for (const name of ["google-chrome", "chromium", "chromium-browser"]) {
    if (spawnSync(name, ["--version"], { stdio: "ignore" }).status === 0) return name;
  }
  return null;
}

const sleep = (ms) => new Promise((done) => setTimeout(done, ms));

const probe = `(async () => {
  const problems = new Set();
  const until = async (test, what) => {
    for (let i = 0; i < 400; i++) {
      if (test()) return;
      await new Promise((done) => setTimeout(done, 20));
    }
    throw new Error("timeout waiting for " + what);
  };
  await document.fonts.ready;

  const pageEls = [...document.querySelectorAll(".page")];
  const routes = pageEls.map((p) => p.id.slice("page-".length));
  const routeSet = new Set(routes);

  // 1. Check duplicate HTML IDs and collisions with page route names (after initializing every page).
  for (const r of routes) {
    location.hash = "#" + r;
    await until(() => document.querySelector(".page.shown")?.id === "page-" + r, "page " + r);
  }

  const seenIds = new Set();
  for (const el of document.querySelectorAll("[id]")) {
    const id = el.id;
    if (seenIds.has(id)) problems.add("duplicate HTML id: #" + id);
    seenIds.add(id);
    if (routeSet.has(id)) problems.add("element id collides with page route: #" + id);
  }

  // 2. Check every internal #hash and #page/anchor link resolves cleanly.
  for (const a of document.querySelectorAll('a[href^="#"]')) {
    const href = a.getAttribute("href").slice(1);
    if (!href || href === "main") continue;
    const [r, anchor] = href.split("/");
    if (!routeSet.has(r)) {
      problems.add("broken page link: #" + href);
      continue;
    }
    if (anchor) {
      const targetPage = document.getElementById("page-" + r);
      if (!targetPage?.querySelector("#" + CSS.escape(anchor))) {
        problems.add("broken anchor link: #" + href);
      }
    }
  }

  // 3. Visit every page, open folds, exercise interactive lab controls, check overflow & table labels.
  let workspaceWidth = 0;
  const hit = { seg: 0, btn: 0, chk: 0, row: 0, part: 0, matrix: 0, trig: 0, amb: 0, reset: 0, apiFilter: 0 };
  for (const r of routes) {
    location.hash = "#" + r;
    await until(() => document.querySelector(".page.shown")?.id === "page-" + r, "page " + r);
    const active = document.querySelector(".page.shown");
    workspaceWidth = Math.max(workspaceWidth, Math.round(active.getBoundingClientRect().width));

    // Open all disclosure folds to audit hidden code/tables too.
    active.querySelectorAll("details.fold").forEach((d) => { d.open = true; });

    const runChecks = (label) => {
      const prefix = label ? r + " (" + label + ")" : r;
      // Verify multi-line SVG edge labels are never truncated by tokenizer offsets.
      for (const edge of active.querySelectorAll("svg.dg g.edge")) {
        const texts = [...edge.querySelectorAll("text.edge-label")].map((t) => t.textContent);
        const joined = texts.join(" ");
        const openBrace = (joined.match(/\\{/g) || []).length;
        const closeBrace = (joined.match(/\\}/g) || []).length;
        if (openBrace !== closeBrace) {
          problems.add(prefix + ": truncated SVG edge label: " + joined);
        }
        const openBrack = (joined.match(/\\[/g) || []).length;
        const closeBrack = (joined.match(/\\]/g) || []).length;
        if (openBrack !== closeBrack) {
          problems.add(prefix + ": truncated SVG edge guard label: " + joined);
        }
      }

      // Check that no visible text accidentally serialized a raw DOM/JS object (e.g. "[object HTMLSpanElement]").
      if (active.innerText.includes("[object ")) {
        problems.add(prefix + ": visible text contains raw '[object ...]' serialization");
      }

      // Check document-level horizontal overflow against clientWidth (excludes vertical scrollbar).
      if (document.documentElement.scrollWidth > document.documentElement.clientWidth + 1) {
        problems.add(prefix + ": document overflows viewport by " + (document.documentElement.scrollWidth - document.documentElement.clientWidth) + " px");
      }

      // Check non-scrollable containers for unintended overflow.
      for (const el of active.querySelectorAll("*")) {
        if (el.closest("svg") || el.clientWidth === 0) continue;
        if (el.matches(".board, pre.code, pre.listing, .output pre, .matrix-wrap, .trace-list, .tl-events")) continue;
        if (window.innerWidth <= 900 && el.matches("table.spec-table")) continue;
        if (el.closest(".board, pre.code, pre.listing, .output, .matrix-wrap, table.spec-table")) continue;
        if (el.scrollWidth > el.clientWidth + 2) {
          const tag = el.tagName.toLowerCase() + (el.className ? "." + String(el.className).trim().split(/\\s+/).join(".") : "");
          problems.add(prefix + ": " + tag + " overflows by " + (el.scrollWidth - el.clientWidth) + " px");
        }
      }

      // Ensure first column labels in spec tables do not split mid-word.
      for (const cell of active.querySelectorAll(".spec-table tr > :is(th, td):first-child")) {
        if (!cell.clientWidth) continue;
        const walker = document.createTreeWalker(cell, NodeFilter.SHOW_TEXT);
        const range = document.createRange();
        while (walker.nextNode()) {
          const node = walker.currentNode;
          for (const match of node.textContent.matchAll(/[A-Za-z0-9_]+/g)) {
            range.setStart(node, match.index);
            range.setEnd(node, match.index + match[0].length);
            if (range.getClientRects().length > 1) {
              problems.add(prefix + ": spec-table first column splits word " + match[0]);
            }
          }
        }
      }
    };

    runChecks("initial");

    // Exercise interactive controls on this page, auditing after each state switch.
    for (const el of active.querySelectorAll(".seg button")) {
      hit.seg++;
      el.click();
      runChecks("seg " + el.textContent.trim());
    }
    for (const el of active.querySelectorAll(".wb-single .btn:not(:disabled), .wb-stage .btn:not(:disabled):not(.btn-trigger):not(.btn-ambient):not(.btn-ghost)")) {
      hit.btn++;
      el.click();
      runChecks("btn " + el.textContent.trim());
    }
    for (const el of active.querySelectorAll(".chk input[type='checkbox']")) {
      hit.chk++;
      el.click();
      runChecks("chk " + (el.parentElement?.textContent || "").trim());
    }
    for (const el of active.querySelectorAll(".code .line.row")) {
      hit.row++;
      el.click();
      runChecks("row " + (el.dataset.n || ""));
    }
    for (const el of active.querySelectorAll("[data-part]")) {
      hit.part++;
      el.click();
      runChecks("part " + el.dataset.part);
    }
    for (const el of active.querySelectorAll(".matrix-table td")) {
      hit.matrix++;
      el.click();
      runChecks("matrix");
    }
    const apiFilter = active.querySelector("#api-filter");
    if (r === "reference" && !apiFilter) {
      problems.add("reference: missing #api-filter input");
    }
    if (apiFilter) {
      hit.apiFilter++;
      // The signature of path has a line break after "Option[", verifying
      // line-break-insensitive signature filtering against a real 3.0.0 return type.
      const total = active.querySelectorAll(".api-entry").length;
      apiFilter.value = "Option[seq[FsmPathHop";
      apiFilter.dispatchEvent(new Event("input"));
      const kept = active.querySelectorAll(".api-entry").length;
      if (kept === 0 || kept >= total) {
        problems.add("reference: the filter " + apiFilter.value + " kept " + kept + " of " + total + " symbols");
      }
      runChecks("api-filter");
      apiFilter.value = "";
      apiFilter.dispatchEvent(new Event("input"));
    }
    // Click up to 6 distinct live triggers + ambient + Reset per workbench (re-querying each time since labs re-render controls).
    for (const wb of active.querySelectorAll(".workbench")) {
      for (let step = 0; step < 6; step++) {
        const trigs = wb.querySelectorAll(".btn-trigger:not(:disabled)");
        if (!trigs.length) break;
        hit.trig++;
        trigs[step % trigs.length].click();
      }
      const amb = wb.querySelector(".btn-ambient:not(:disabled)");
      if (amb) {
        hit.amb++;
        amb.click();
      }
      runChecks("live");
      const resetBtn = wb.querySelector(".btn-ghost:not(:disabled)");
      if (resetBtn) {
        hit.reset++;
        resetBtn.click();
      }
    }

    runChecks("final");
  }

  for (const [kind, count] of Object.entries(hit)) {
    if (count === 0) problems.add("browser audit selector matched 0 elements for: " + kind);
  }

  // 4. Exercise command palette (Ctrl+K), skip link, rail collapse toggle, and dark theme switch.
  location.hash = "#drivers";
  await until(() => document.querySelector(".page.shown")?.id === "page-drivers", "page drivers");
  document.querySelector(".skip-link")?.click();
  await new Promise((done) => setTimeout(done, 50));
  if (document.querySelector(".page.shown")?.id !== "page-drivers") {
    problems.add("skip-link reset current page away from #drivers");
  }

  // Each button of the top bar needs a name, also where the CSS hides its text.
  for (const b of document.querySelectorAll(".topbar button")) {
    if (!b.getAttribute("aria-label") && !b.innerText.trim()) {
      problems.add("top bar button has no name: #" + b.id);
    }
  }

  document.getElementById("search-open")?.click();
  const cmdInput = document.getElementById("cmd-input");
  if (!cmdInput || document.getElementById("cmd-modal").hidden) {
    problems.add("command palette failed to open");
  } else {
    cmdInput.value = "driver";
    cmdInput.dispatchEvent(new Event("input"));
    if (document.querySelectorAll("#cmd-results a").length === 0) {
      problems.add("command palette returned 0 results for 'driver'");
    }
    cmdInput.value = "at";
    cmdInput.dispatchEvent(new Event("input"));
    const atTitles = [...document.querySelectorAll("#cmd-results a span")].map((s) => s.textContent.trim());
    if (!atTitles.includes("at")) {
      problems.add("command palette search for 'at' did not include exact API symbol 'at'");
    }
    document.dispatchEvent(new KeyboardEvent("keydown", { key: "Escape" }));
  }

  // The rail button must announce what the page shows, at each audited width.
  const railShown = () => getComputedStyle(document.querySelector(".rail")).display !== "none";
  const checkRailState = (when) => {
    const said = document.getElementById("rail-toggle").getAttribute("aria-expanded");
    if (said !== String(railShown())) {
      problems.add("rail toggle has aria-expanded=" + said + " " + when + ", and the rail is " + (railShown() ? "visible" : "hidden"));
    }
  };
  checkRailState("before a click");
  document.getElementById("rail-toggle").click();
  checkRailState("after one click");
  document.getElementById("rail-toggle").click();
  checkRailState("after two clicks");

  if (window.innerWidth > 900) {
    const wsBeforeCollapse = Math.round(document.querySelector(".workspace").getBoundingClientRect().width);
    document.getElementById("rail-toggle")?.click();
    const wideAfterCollapse = Math.round(document.querySelector(".workspace").getBoundingClientRect().width);
    document.getElementById("rail-toggle")?.click();
    if (wideAfterCollapse <= wsBeforeCollapse + 100) {
      problems.add("collapsing rail did not expand fluid workspace width");
    }
  }

  document.getElementById("theme-toggle")?.click();
  if (document.documentElement.getAttribute("data-theme") !== "dark") {
    problems.add("theme toggle did not activate dark mode");
  }
  document.getElementById("theme-toggle")?.click();

  return { problems: [...problems], workspaceWidth };
})()`;

const ANSWER_MS = 120000;

async function audit(chrome, pageUrl, [width, height], shotDir = "") {
  const profile = mkdtempSync(path.join(tmpdir(), "fefsm-widths-"));
  const child = spawn(
    chrome,
    ["--headless=new", "--disable-gpu", "--no-sandbox", "--remote-debugging-port=0", `--user-data-dir=${profile}`, `--window-size=${width},${height}`, "about:blank"],
    { stdio: "ignore" },
  );
  const exited = new Promise((done) => child.once("exit", done));
  let socket;
  try {
    let target;
    for (let i = 0; i < 100 && !target; i++) {
      try {
        const file = path.join(profile, "DevToolsActivePort");
        if (existsSync(file)) {
          const port = readFileSync(file, "utf8").split("\n")[0].trim();
          target = (await (await fetch(`http://127.0.0.1:${port}/json`)).json()).find((t) => t.type === "page");
        }
      } catch {}
      if (!target) await sleep(100);
    }
    if (!target) throw new Error("the browser did not start");
    socket = new WebSocket(target.webSocketDebuggerUrl);
    await new Promise((done, fail) => {
      socket.onopen = done;
      socket.onerror = fail;
    });
    let id = 0;
    const waiting = new Map();
    const events = [];
    const runtimeErrors = [];
    socket.onmessage = (message) => {
      const data = JSON.parse(message.data);
      if (data.id && waiting.has(data.id)) {
        const req = waiting.get(data.id);
        waiting.delete(data.id);
        if (data.error) req.fail(new Error(`CDP error (${data.error.code}): ${data.error.message}`));
        else req.done(data);
      } else {
        events.push(data);
        if (data.method === "Runtime.exceptionThrown") {
          runtimeErrors.push("JS exception: " + (data.params?.exceptionDetails?.exception?.description || data.params?.exceptionDetails?.text || "unknown"));
        } else if (data.method === "Runtime.consoleAPICalled" && data.params?.type === "error") {
          runtimeErrors.push("console.error: " + (data.params.args || []).map((a) => a.value || a.description).join(" "));
        } else if (data.method === "Log.entryAdded" && data.params?.entry?.level === "error") {
          const url = data.params.entry.url ? ` (${data.params.entry.url})` : "";
          runtimeErrors.push("browser log error: " + (data.params.entry.text || "unknown") + url);
        }
      }
    };
    let closedReason = "";
    const failAll = (why) => {
      if (!closedReason) closedReason = why;
      for (const req of waiting.values()) req.fail(new Error(why));
      waiting.clear();
    };
    socket.onclose = () => failAll("the socket to the browser closed");
    child.once("exit", () => failAll("the browser stopped"));
    const send = (method, params = {}) =>
      new Promise((done, fail) => {
        if (closedReason) {
          fail(new Error(closedReason));
          return;
        }
        const n = ++id;
        const timer = setTimeout(() => {
          waiting.delete(n);
          fail(new Error(`browser timeout on ${method}`));
        }, ANSWER_MS);
        waiting.set(n, {
          done: (data) => (clearTimeout(timer), done(data)),
          fail: (error) => (clearTimeout(timer), fail(error)),
        });
        socket.send(JSON.stringify({ id: n, method, params }));
      });
    await send("Page.enable");
    await send("Runtime.enable");
    await send("Log.enable");
    await send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor: 1, mobile: false });
    events.length = 0;
    await send("Page.navigate", { url: pageUrl });
    for (let i = 0; i < 300 && !events.some((e) => e.method === "Page.loadEventFired"); i++) await sleep(50);
    if (!events.some((e) => e.method === "Page.loadEventFired")) throw new Error("page did not load in 15 s");

    if (shotDir) {
      mkdirSync(shotDir, { recursive: true });
      const shots = [
        ["overview", "", "light", "overview_light.png"],
        ["modeling", "groups-constraints", "light", "modeling_checkout_light.png"],
        ["drivers", "", "light", "drivers_light.png"],
        ["drivers", "visit-lifecycle", "dark", "drivers_lifecycle_dark.png"],
        ["composition", "", "light", "composition_light.png"],
        ["verification", "", "light", "verification_light.png"],
      ];
      for (const [routeName, anchor, theme, file] of shots) {
        await send("Runtime.evaluate", {
          expression: `(() => {
            const isDark = document.documentElement.getAttribute("data-theme") === "dark";
            if ((${JSON.stringify(theme)} === "dark") !== isDark) document.getElementById("theme-toggle")?.click();
            document.querySelectorAll("details.fold").forEach(d => d.open = false);
            location.hash = "#" + ${JSON.stringify(routeName)} + (${JSON.stringify(anchor)} ? "/" + ${JSON.stringify(anchor)} : "");
            if (!${JSON.stringify(anchor)}) window.scrollTo(0, 0);
          })()`,
        });
        await sleep(200);
        const cap = await send("Page.captureScreenshot", { format: "png" });
        writeFileSync(path.join(shotDir, file), Buffer.from(cap.result.data, "base64"));
      }
      // Restore light theme and overview before running the interactive audit probe.
      await send("Runtime.evaluate", {
        expression: `if (document.documentElement.getAttribute("data-theme") === "dark") document.getElementById("theme-toggle")?.click(); location.hash = "#overview";`,
      });
      await sleep(100);
    }

    const reply = await send("Runtime.evaluate", { expression: probe, awaitPromise: true, returnByValue: true });
    if (reply.result?.exceptionDetails) {
      const msg = reply.result.exceptionDetails.exception?.description || "probe failed";
      const extra = runtimeErrors.length ? "\nruntimeErrors:\n  " + runtimeErrors.join("\n  ") : "";
      throw new Error(msg + extra);
    }
    const res = reply.result.result.value;

    return { problems: [...res.problems, ...runtimeErrors], workspaceWidth: res.workspaceWidth };
  } finally {
    try {
      socket?.close();
    } catch {}
    child.kill();
    await Promise.race([exited, sleep(5000)]);
    for (let i = 0; i < 50; i++) {
      try {
        rmSync(profile, { recursive: true, force: true });
        break;
      } catch {
        await sleep(100);
      }
    }
  }
}

const chrome = browser();
if (!chrome) {
  // A run in CI must do the audit. Without this, a runner with no browser
  // would pass the docs check with the audit left out.
  const inCi = process.env.CI && !["0", "false"].includes(process.env.CI.toLowerCase());
  if (inCi) {
    console.log("no Chrome or Chromium, and CI is set: the browser audit must run (set CHROME to a browser)");
    process.exit(1);
  }
  console.log("no Chrome or Chromium, skipping browser audit");
  process.exit(0);
}

// The audit talks to Chrome via global `WebSocket` (built into Node.js 22+).
if (typeof WebSocket === "undefined") {
  console.log(`the browser audit needs Node.js 22 or later, and this is ${process.version}`);
  process.exit(1);
}

const { server, url: pageUrl } = await startServer();
let failures = 0;
const widthsMeasured = new Map();
try {
  for (const size of SIZES) {
    const shotDir = size[0] === 1440 && process.env.SHOT_DIR ? process.env.SHOT_DIR : "";
    const { problems, workspaceWidth } = await audit(chrome, pageUrl, size, shotDir);
    widthsMeasured.set(size[0], workspaceWidth);
    console.log(`${size[0]} x ${size[1]} (workspace ${workspaceWidth}px): ${problems.length} problems`);
    for (const p of problems.slice(0, 20)) console.log("  " + p);
    failures += problems.length;
  }
} finally {
  server.close();
}

if (widthsMeasured.get(1920) <= widthsMeasured.get(1200) + 500) {
  console.log(`  fluid width check failed: 1920px workspace=${widthsMeasured.get(1920)}px vs 1200px=${widthsMeasured.get(1200)}px`);
  failures++;
}

process.exit(failures === 0 ? 0 : 1);
