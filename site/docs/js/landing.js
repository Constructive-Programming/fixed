/* Landing-page progressive enhancement: Fixed code highlighting + curl copy button.
   (Showcase tab switching uses pure CSS :checked radio inputs and works even without JS.) */
(function () {
  "use strict";

  var KEYWORDS = new Set([
    "if", "else", "match", "handle", "let", "resume", "return",
    "forall", "suchThat", "implies", "is", "of", "with", "as", "extends",
    "in", "mod", "par", "impossible", "unreachable",
    "fn", "cap", "data", "codata", "effect", "type", "prop", "satisfies",
    "use", "using", "pub", "linear", "affine", "multishot", "fip",
    "rec", "assume", "strict", "singular", "consume", "true", "false"
  ]);

  var PRIM_TYPES = new Set([
    "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64",
    "bool", "char", "Self", "self", "Part"
  ]);

  var TOKEN_RE =
    /(\/\/[^\n]*)|(\b[a-z_][A-Za-z0-9_]*"(?:\\.|[^"\\\n])*"|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])')|(\b\d[\d_]*(?:\.\d[\d_]*(?:[eE][+-]?\d+)?)?\b)|(\b[A-Za-z_][A-Za-z0-9_]*\b)/g;

  function escapeHtml(str) {
    return str.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }

  function highlightFixed(source) {
    var out = "";
    var last = 0;
    TOKEN_RE.lastIndex = 0;
    var m;
    while ((m = TOKEN_RE.exec(source)) !== null) {
      if (m.index > last) out += escapeHtml(source.slice(last, m.index));
      var text = m[0];
      if (m[1]) out += '<span class="fx-tok-com">' + escapeHtml(m[1]) + "</span>";
      else if (m[2]) out += '<span class="fx-tok-str">' + escapeHtml(m[2]) + "</span>";
      else if (m[3]) out += '<span class="fx-tok-num">' + escapeHtml(m[3]) + "</span>";
      else if (m[4]) {
        if (KEYWORDS.has(m[4])) out += '<span class="fx-tok-kw">' + escapeHtml(m[4]) + "</span>";
        else if (PRIM_TYPES.has(m[4]) || /^[A-Z]/.test(m[4])) out += '<span class="fx-tok-type">' + escapeHtml(m[4]) + "</span>";
        else out += escapeHtml(m[4]);
      }
      last = m.index + text.length;
    }
    if (last < source.length) out += escapeHtml(source.slice(last));
    return out;
  }

  function copyText(text) {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
      return navigator.clipboard.writeText(text);
    }
    return new Promise(function (resolve, reject) {
      try {
        var ta = document.createElement("textarea");
        ta.value = text;
        ta.setAttribute("readonly", "");
        ta.style.position = "fixed";
        ta.style.opacity = "0";
        document.body.appendChild(ta);
        ta.select();
        document.execCommand("copy");
        document.body.removeChild(ta);
        resolve();
      } catch (e) {
        reject(e);
      }
    });
  }

  function init() {
    document.querySelectorAll("[data-fx-code]").forEach(function (el) {
      el.innerHTML = highlightFixed(el.textContent || "");
    });

    document.querySelectorAll("[data-copy-target]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var target = document.getElementById(btn.getAttribute("data-copy-target"));
        if (!target) return;
        copyText(target.textContent.trim()).then(function () {
          var prev = btn.textContent;
          btn.textContent = "Copied!";
          setTimeout(function () {
            btn.textContent = prev;
          }, 1600);
        });
      });
    });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
