/* The one script of the documentation site. Every page reads and links without it. It adds three
   things: a list of what the search finds as you type, with the key "/" to reach the box; the
   filters above a list; and a mark, in a page's contents, of the place being read. It loads one
   file, the site's own search file, when a search box is first used, and nothing from anywhere
   else. It stores nothing. */
(function () {
  "use strict";

  var here = document.currentScript ? document.currentScript.src : "";
  var base = here.slice(0, here.lastIndexOf("/") + 1);
  var each = function (list, f) { Array.prototype.forEach.call(list, f); };

  // ---- The search

  // The value of the search file: { notice: the notice that the data carries, which the script
  // does not use; none: what to say when nothing is found; kinds: [...];
  // items: [[kind, name, words, address], ...] }. The script has no sentence of its own.
  var found = null;
  var waiting = [];

  function load(then) {
    if (found) { then(); return; }
    waiting.push(then);
    if (waiting.length > 1) { return; }
    var file = document.createElement("script");
    file.src = base + "search-index.js";
    file.onload = function () {
      found = window.CODICIL_SEARCH || { kinds: [], items: [] };
      waiting.forEach(function (f) { f(); });
      waiting = [];
    };
    document.head.appendChild(file);
  }

  function score(item, words, whole) {
    var name = item[1].toLowerCase(), more = item[2].toLowerCase(), total = 0;
    for (var i = 0; i < words.length; i++) {
      var at = name.indexOf(words[i]);
      if (at === 0) { total += 60; }
      else if (at > 0 && /[.\s§-]/.test(name.charAt(at - 1))) { total += 45; }
      else if (at > 0) { total += 30; }
      else if (more.indexOf(words[i]) >= 0) { total += 10; }
      else { return 0; }
    }
    if (name === whole || name === "§" + whole) { total += 100; }
    return total;     // above 0: every word was found
  }

  function find(text) {
    var whole = text.toLowerCase().trim();
    var words = whole.split(/\s+/).filter(Boolean), hits = [];
    if (!words.length) { return hits; }
    for (var i = 0; i < found.items.length; i++) {
      var s = score(found.items[i], words, whole);
      if (s > 0) { hits.push([s, found.items[i][0], i]); }
    }
    // The better match first; of two as good, the kind of the greater weight (the kinds stand
    // in that order); then the order of the file.
    hits.sort(function (a, b) { return b[0] - a[0] || a[1] - b[1] || a[2] - b[2]; });
    return hits.slice(0, 14).map(function (h) { return found.items[h[2]]; });
  }

  function search(form, n) {
    var input = form.querySelector("input"), list = form.querySelector(".results");
    var chosen = -1;
    if (!input || !list) { return; }
    list.id = "results-" + n;
    list.setAttribute("role", "listbox");
    input.setAttribute("role", "combobox");
    input.setAttribute("aria-controls", list.id);
    input.setAttribute("aria-expanded", "false");

    function close() {
      list.hidden = true;
      chosen = -1;
      input.setAttribute("aria-expanded", "false");
      input.removeAttribute("aria-activedescendant");
    }

    function show() {
      list.textContent = "";
      chosen = -1;
      if (!input.value.trim()) { close(); return; }
      var hits = find(input.value);
      if (!hits.length) {
        var none = document.createElement("p");
        none.textContent = found.none || "";
        list.appendChild(none);
      }
      hits.forEach(function (item, i) {
        var a = document.createElement("a");
        a.href = base + item[3];
        a.id = list.id + "-" + i;
        a.setAttribute("role", "option");
        [["kind", found.kinds[item[0]]], ["name", item[1]], ["what", item[2]]].forEach(function (part) {
          if (!part[1]) { return; }
          var span = document.createElement("span");
          span.className = part[0];
          span.textContent = part[1];
          a.appendChild(span);
        });
        list.appendChild(a);
      });
      list.hidden = false;
      input.setAttribute("aria-expanded", "true");
    }

    function move(by) {
      var links = list.querySelectorAll("a");
      if (!links.length) { return; }
      if (chosen >= 0) { links[chosen].removeAttribute("aria-selected"); }
      chosen = (chosen + by + links.length) % links.length;
      links[chosen].setAttribute("aria-selected", "true");
      links[chosen].scrollIntoView({ block: "nearest" });
      input.setAttribute("aria-activedescendant", links[chosen].id);
    }

    input.addEventListener("focus", function () { load(function () { if (input.value) { show(); } }); });
    input.addEventListener("input", function () { load(show); });
    input.addEventListener("keydown", function (e) {
      if (e.key === "ArrowDown") { e.preventDefault(); move(1); }
      else if (e.key === "ArrowUp") { e.preventDefault(); move(-1); }
      else if (e.key === "Escape") { close(); }
      else if (e.key === "Enter" && !list.hidden) {
        // With the list open, Enter goes to the result chosen, or to the first. When nothing
        // was found it goes to the list of every identifier, without the words, as the list
        // says. With the list closed, the form is sent as it is without the script.
        var links = list.querySelectorAll("a");
        e.preventDefault();
        window.location.href = links.length ? links[Math.max(chosen, 0)].href : form.action;
      }
    });
    document.addEventListener("click", function (e) { if (!form.contains(e.target)) { close(); } });
  }

  function searches() {
    var forms = document.querySelectorAll("form.search");
    each(forms, search);
    document.addEventListener("keydown", function (e) {
      var t = e.target, typing = t && (t.tagName === "INPUT" || t.tagName === "TEXTAREA");
      if (e.key === "/" && !typing && !e.ctrlKey && !e.metaKey && !e.altKey && forms.length) {
        var box = forms[forms.length - 1].querySelector("input");
        e.preventDefault();
        box.focus();
        box.select();
      }
    });
  }

  // ---- Filters: a form of class "filters" filters the elements that its data-for selects.

  function filters() {
    each(document.querySelectorAll("form.filters"), function (form) {
      var target = form.getAttribute("data-for");
      var rows = document.querySelectorAll(target);
      var out = form.querySelector("output"), text = form.querySelector("input[type=search]");
      var groups = form.querySelectorAll("fieldset[data-facet]");
      if (!rows.length) { return; }

      function run() {
        var words = text ? text.value.toLowerCase().split(/\s+/).filter(Boolean) : [], shown = 0;
        each(rows, function (row) {
          var keep = true;
          each(groups, function (group) {
            var ticked = group.querySelectorAll("input:checked");
            if (!ticked.length) { return; }
            var has = (row.getAttribute("data-" + group.getAttribute("data-facet")) || "").split(" ");
            var any = false;
            each(ticked, function (box) { if (has.indexOf(box.value) >= 0) { any = true; } });
            if (!any) { keep = false; }
          });
          if (keep && words.length) {
            var content = row.textContent.toLowerCase();
            words.forEach(function (w) { if (content.indexOf(w) < 0) { keep = false; } });
          }
          row.hidden = !keep;
          if (keep) { shown++; }
        });
        if (out) { out.textContent = shown + " of " + rows.length + " shown"; }
        // A heading whose list has nothing left to show is hidden with it.
        each(document.querySelectorAll("[data-empties]"), function (part) {
          part.hidden = !part.querySelector(target.replace(/([^,]+)/g, "$1:not([hidden])"));
        });
      }

      form.hidden = false;
      form.addEventListener("submit", function (e) { e.preventDefault(); });
      form.addEventListener("input", run);
      form.addEventListener("change", run);
      var asked = new URLSearchParams(window.location.search).get("q");
      if (text && asked) { text.value = asked; }
      run();
    });
  }

  // ---- The contents of a page: closed on a narrow screen, and the place being read is marked.

  function contents() {
    var side = document.querySelector(".side details");
    if (!side) { return; }
    if (window.matchMedia("(max-width: 64rem)").matches) { side.open = false; }
    if (!("IntersectionObserver" in window)) { return; }
    var links = {}, current = null, box = side.parentNode;
    each(side.querySelectorAll("a"), function (a) {
      var address = a.getAttribute("href") || "";
      if (address.charAt(0) === "#") { links[decodeURIComponent(address.slice(1))] = a; }
    });
    var watcher = new IntersectionObserver(function (seen) {
      seen.forEach(function (s) {
        if (!s.isIntersecting || !links[s.target.id]) { return; }
        if (current) { current.classList.remove("here"); }
        current = links[s.target.id];
        current.classList.add("here");
        if (side.open && (current.offsetTop < box.scrollTop ||
                          current.offsetTop > box.scrollTop + box.clientHeight - 40)) {
          box.scrollTop = current.offsetTop - box.clientHeight / 2;
        }
      });
    }, { rootMargin: "0px 0px -75% 0px" });
    Object.keys(links).forEach(function (id) {
      var place = document.getElementById(id);
      if (place) { watcher.observe(place); }
    });
  }

  document.addEventListener("DOMContentLoaded", function () {
    searches();
    filters();
    contents();
  });
}());
