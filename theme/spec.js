// LeanVM foundations: what the reader sees of each block (mathematics, Lean, helper
// structures, notes on leanVM), and previews of Lean names and of references. The view
// is kept in localStorage; theme/head.hbs applies it before the page is drawn.
(function () {
  "use strict";
  var root = document.documentElement;
  var VIEWS = ["math", "side", "stack", "lean"];
  var DATA = window.LVF || { decls: {}, labels: {} };

  function store(key, value) {
    try { localStorage.setItem(key, value); } catch (e) { /* private mode */ }
  }
  function load(key, dflt) {
    try { return localStorage.getItem(key) || dflt; } catch (e) { return dflt; }
  }
  function view() {
    for (var i = 0; i < VIEWS.length; i++) {
      if (root.classList.contains("view-" + VIEWS[i])) return VIEWS[i];
    }
    return "side";
  }
  function notesOn() { return !root.classList.contains("notes-off"); }
  function all(sel, el) { return Array.prototype.slice.call((el || document).querySelectorAll(sel)); }

  // ---------------------------------------------------------------- global view

  function setView(v) {
    VIEWS.forEach(function (x) { root.classList.remove("view-" + x); });
    root.classList.add("view-" + v);
    store("lvf-view", v);
    all(".pair").forEach(function (p) { p.classList.remove("flip-math", "flip-lean"); });
    all(".prose.flip").forEach(function (p) { p.classList.remove("flip"); });
    refresh();
  }
  function setNotes(on) {
    root.classList.toggle("notes-off", !on);
    store("lvf-notes", on ? "on" : "off");
    all(".pair").forEach(function (p) { p.classList.remove("flip-notes"); });
    refresh();
  }
  function setHelpers(open) {
    all("details.lean-helper").forEach(function (d) { d.open = open; });
    store("lvf-helpers", open ? "open" : "closed");
    refresh();
  }

  // ---------------------------------------------------------------- toolbar

  function button(label, title, key, attrs) {
    var b = document.createElement("button");
    b.type = "button";
    b.title = title + (key ? " (key " + key + ")" : "");
    b.innerHTML = label + (key ? '<span class="k">' + key + "</span>" : "");
    for (var a in attrs || {}) b.setAttribute(a, attrs[a]);
    return b;
  }

  function toolbar() {
    var right = document.querySelector("#mdbook-menu-bar .right-buttons") ||
                document.querySelector(".menu-bar .right-buttons");
    if (!right) return;
    var bar = document.createElement("div");
    bar.className = "lvf-bar";
    bar.setAttribute("role", "toolbar");
    bar.setAttribute("aria-label", "What to show");
    var seg = document.createElement("div");
    seg.className = "lvf-seg";
    seg.appendChild(button('<span class="word">Math</span>',
                           "Mathematics only", "1", { "data-view": "math" }));
    seg.appendChild(button("Side by side", "Mathematics and Lean, side by side", "2",
                           { "data-view": "side", "class": "opt-side" }));
    seg.appendChild(button("Stacked", "Mathematics and Lean, one above the other", "3",
                           { "data-view": "stack" }));
    seg.appendChild(button('<span class="word">Lean</span>', "Lean only", "4", { "data-view": "lean" }));
    bar.appendChild(seg);
    bar.appendChild(button("Notes", "Show or hide the notes on leanVM", "n", { "data-act": "notes" }));
    bar.appendChild(button("Helpers", "Open or close all helper structures", "h", { "data-act": "helpers" }));
    right.insertBefore(bar, right.firstChild);
    bar.addEventListener("click", function (e) {
      var b = e.target.closest("button");
      if (!b) return;
      if (b.dataset.view) setView(b.dataset.view);
      else if (b.dataset.act === "notes") setNotes(!notesOn());
      else if (b.dataset.act === "helpers") setHelpers(!helpersOpen());
    });
  }
  function helpersOpen() {
    var d = all("details.lean-helper");
    return d.length > 0 && d.every(function (x) { return x.open; });
  }

  // ---------------------------------------------------------------- per block

  function shown(p, part) {
    var v = view();
    if (part === "math") return (v !== "lean") !== p.classList.contains("flip-math");
    if (part === "lean") return (v !== "math") !== p.classList.contains("flip-lean");
    return notesOn() !== p.classList.contains("flip-notes");
  }

  function pairTools() {
    all(".pair").forEach(function (p) {
      var bridge = p.querySelector(".pair-bridge");
      if (!bridge) return;
      var tools = document.createElement("span");
      tools.className = "pair-tools";
      if (p.querySelector(".pair-math"))
        tools.appendChild(button("Math", "Show or hide the mathematics of this block", "", { "data-part": "math" }));
      tools.appendChild(button("Lean", "Show or hide the Lean of this block", "", { "data-part": "lean" }));
      if (p.querySelector(".pair-notes"))
        tools.appendChild(button("Notes", "Show or hide the notes on leanVM of this block", "", { "data-part": "notes" }));
      bridge.appendChild(tools);
      tools.addEventListener("click", function (e) {
        var b = e.target.closest("button");
        if (!b) return;
        p.classList.toggle("flip-" + b.dataset.part);
        refresh();
      });
    });
    all(".prose").forEach(function (el) {
      el.addEventListener("click", function () {
        if (view() === "lean" && !el.classList.contains("flip")) {
          el.classList.add("flip");
          refresh();
        }
      });
    });
  }

  // below this width, the side-by-side view is drawn as the stacked one
  var WIDE = window.matchMedia("(min-width: 1180px)");

  function refresh() {
    var v = view();
    var drawn = (v === "side" && !WIDE.matches) ? "stack" : v;
    all(".lvf-bar [data-view]").forEach(function (b) {
      b.setAttribute("aria-pressed", String(b.dataset.view === drawn));
    });
    var n = document.querySelector('.lvf-bar [data-act="notes"]');
    if (n) n.setAttribute("aria-pressed", String(notesOn()));
    var h = document.querySelector('.lvf-bar [data-act="helpers"]');
    if (h) h.setAttribute("aria-pressed", String(helpersOpen()));
    all(".pair").forEach(function (p) {
      all(".pair-tools button", p).forEach(function (b) {
        var on = shown(p, b.dataset.part);
        if (b.dataset.part === "notes") on = on && shown(p, "lean");
        b.setAttribute("aria-pressed", String(on));
      });
    });
    sticky();
  }

  // a Lean column that fits on the screen stays in view beside long mathematics
  function sticky() {
    var room = window.innerHeight - 90;
    all(".pair-side").forEach(function (s) {
      s.classList.remove("sticky");
      if (view() === "side" && s.offsetHeight > 0 && s.offsetHeight < room) s.classList.add("sticky");
    });
  }

  // ---------------------------------------------------------------- keys

  function keys() {
    document.addEventListener("keydown", function (e) {
      if (e.ctrlKey || e.altKey || e.metaKey) return;
      var t = e.target;
      if (t && (t.tagName === "INPUT" || t.tagName === "TEXTAREA" || t.isContentEditable)) return;
      var i = ["1", "2", "3", "4"].indexOf(e.key);
      if (i >= 0) { setView(VIEWS[i]); e.preventDefault(); }
      else if (e.key === "n") { setNotes(!notesOn()); e.preventDefault(); }
      else if (e.key === "h") { setHelpers(!helpersOpen()); e.preventDefault(); }
    });
  }

  // ---------------------------------------------------------------- previews

  var pop, popFor = null, showTimer = 0, hideTimer = 0;

  function esc(s) {
    return String(s).replace(/[&<>"]/g, function (c) {
      return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c];
    });
  }

  function declHtml(name) {
    var d = DATA.decls[name];
    if (!d) return null;
    var h = '<div class="pop-head"><span class="pop-kind">' + esc(d.k) + '</span><span class="pop-name">' +
            esc(name) + "</span></div>";
    if (d.d) h += '<div class="pop-doc">' + d.d + "</div>";
    h += '<pre class="lean-code"><code>' + d.s + "</code></pre>";
    if (d.m) {
      h += '<div class="pop-math">⇄ <a href="' + esc(d.mh) + '">' + esc(d.m) + "</a>" +
           ' <span class="pop-where">· ' + esc(d.sec) + "</span></div>";
    } else {
      h += '<div class="pop-math pop-where">Not shown in the text.</div>';
    }
    return h;
  }

  function refHtml(key) {
    var l = DATA.labels[key];
    if (!l) return null;
    var part = l.p.replace("part-", "Part ");
    return '<div class="pop-head"><span class="pop-name" style="font-family:inherit">' + esc(key) +
           "</span><span class=\"pop-where\">" + esc(l.t) + " · " + esc(part) + "</span></div>" +
           (l.x ? '<div class="pop-text">' + l.x + "</div>" : "");
  }

  function place(target) {
    var r = target.getBoundingClientRect();
    pop.style.left = "0px";
    pop.style.top = "0px";
    var w = pop.offsetWidth, h = pop.offsetHeight;
    var x = Math.min(Math.max(8, r.left + window.scrollX), window.scrollX + document.documentElement.clientWidth - w - 8);
    var below = r.bottom + 8, above = r.top - h - 8;
    var y = (below + h < window.innerHeight || above < 60) ? below : above;
    pop.style.left = x + "px";
    pop.style.top = (y + window.scrollY) + "px";
  }

  function show(target) {
    var html = target.dataset.decl ? declHtml(target.dataset.decl) : refHtml(target.dataset.ref);
    if (!html) return;
    pop.innerHTML = html;
    popFor = target;
    place(target);
    pop.classList.add("on");
  }
  function hide() {
    pop.classList.remove("on");
    popFor = null;
  }

  function previews() {
    pop = document.createElement("div");
    pop.id = "lvf-pop";
    pop.setAttribute("role", "tooltip");
    document.body.appendChild(pop);
    var SEL = "a[data-decl], a.xref[data-ref]";
    document.addEventListener("mouseover", function (e) {
      if (pop.contains(e.target)) { clearTimeout(hideTimer); return; }
      var t = e.target.closest && e.target.closest(SEL);
      if (!t) return;
      clearTimeout(hideTimer);
      clearTimeout(showTimer);
      if (t === popFor) return;
      showTimer = setTimeout(function () { show(t); }, 160);
    });
    document.addEventListener("mouseout", function (e) {
      var t = e.target.closest && (e.target.closest(SEL) || (pop.contains(e.target) && pop));
      if (!t) return;
      clearTimeout(showTimer);
      hideTimer = setTimeout(hide, 180);
    });
    window.addEventListener("scroll", function () { if (popFor) hide(); }, { passive: true });
    document.addEventListener("keydown", function (e) { if (e.key === "Escape") hide(); });
  }

  // ---------------------------------------------------------------- go to a target

  // Make the target of the URL visible (open its block, its helper), then mark it.
  function reveal(id, scroll) {
    if (!id) return;
    var el = document.getElementById(id);
    if (!el) return;
    var changed = false;
    var p = el.closest(".pair");
    if (p) {
      if (el.closest(".pair-side") && !shown(p, "lean")) { p.classList.toggle("flip-lean"); changed = true; }
      if (el.closest(".pair-math") && !shown(p, "math")) { p.classList.toggle("flip-math"); changed = true; }
    }
    var d = el.closest("details");
    if (d && !d.open) { d.open = true; changed = true; }
    var pr = el.closest(".prose");
    if (pr && view() === "lean" && !pr.classList.contains("flip")) { pr.classList.add("flip"); changed = true; }
    if (changed) refresh();
    if (changed || scroll) el.scrollIntoView({ block: "center" });
    var mark = el.classList.contains("pair") ? el.querySelector(".pair-bridge") : el;
    mark.classList.remove("lvf-flash");
    void mark.offsetWidth;
    mark.classList.add("lvf-flash");
  }
  function hashId() {
    try { return decodeURIComponent(location.hash.slice(1)); } catch (e) { return location.hash.slice(1); }
  }

  // ---------------------------------------------------------------- start

  function start() {
    toolbar();
    pairTools();
    if (load("lvf-helpers", "closed") === "open") {
      all("details.lean-helper").forEach(function (d) { d.open = true; });
    }
    all("details.lean-helper").forEach(function (d) { d.addEventListener("toggle", refresh); });
    keys();
    previews();
    refresh();
    reveal(hashId(), false);
    window.addEventListener("hashchange", function () { reveal(hashId(), false); });
    window.addEventListener("resize", refresh);
    window.addEventListener("load", sticky);
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start);
  else start();
})();
