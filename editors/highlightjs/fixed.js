/*
 * highlight.js language definition for Fixed.
 * SPDX-License-Identifier: MIT
 *
 * Usage:
 *   const hljs = require("highlight.js");
 *   hljs.registerLanguage("fixed", require("./fixed.js"));
 *   hljs.highlight(code, { language: "fixed" }).value;
 *
 * Browser:
 *   <script src="highlight.min.js"></script>
 *   <script src="fixed.js"></script>
 *   <script>hljs.registerLanguage("fixed", fixed);</script>
 */
(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.fixed = factory();
  }
})(typeof self !== "undefined" ? self : this, function () {
  "use strict";

  function sequence(begin, beginScope) {
    return { begin: begin, beginScope: beginScope, relevance: 0 };
  }

  const LOWER = /[a-z_][A-Za-z0-9_]*/;
  const UPPER = /[A-Z][A-Za-z0-9_]*/;

  return function fixed(hljs) {
    // Fixed v0.4.26 has 36 reserved words. `assume`, `strict`, `singular`,
    // `codata`, `rec` and `consume` are contextual and are handled by the modes below.
    const KEYWORDS = {
      keyword:
        "if else match handle do let resume return " +
        "forall suchThat implies is of with as extends in mod par " +
        "impossible unreachable " +
        "fn cap data effect type prop satisfies use using pub linear affine multishot fip",
      type: "u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 bool char",
      literal: "true false",
      built_in: "Self self Part",
    };

    const FUNCTION_CALL = {
      className: "title.function.invoke",
      begin:
        /\b(?!(?:if|else|match|handle|do|let|resume|return|forall|suchThat|implies|is|of|with|as|extends|in|mod|par|impossible|unreachable|fn|cap|data|effect|type|prop|satisfies|use|using|pub|linear|affine|multishot|fip|true|false|Self|self)\b)[a-z_][A-Za-z0-9_]*(?=\s*\()/,
      relevance: 0,
    };

    // `s"…"`: a name that touches the quote makes the string an interpolated one.
    const HOLE = { className: "subst", begin: /\$\{/, end: /\}/, keywords: KEYWORDS };
    const BRACES = { begin: /\{/, end: /\}/, keywords: KEYWORDS };
    const INTERPOLATED = {
      className: "string",
      begin: /\b[a-z_][A-Za-z0-9_]*"/,
      end: /"/,
      illegal: /\n/,
      contains: [
        { begin: /\\[^$\n]|\$\$/ },
        { className: "subst", begin: /\$[a-z_][A-Za-z0-9_]*/ },
        HOLE,
      ],
    };

    const language = {
      name: "Fixed",
      aliases: ["fixed"],
      keywords: KEYWORDS,
      contains: [
        hljs.COMMENT("//", "$"),
        INTERPOLATED,
        hljs.QUOTE_STRING_MODE,
        {
          className: "string",
          begin: /'(?:[^'\\]|\\.)'/,
        },
        {
          className: "number",
          begin: /\b\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?\b/,
        },
        sequence([/\bSelf\b/, /\s*\.\s*/, /\bfn\b/, /\s+/, LOWER], { 1: "built_in", 3: "keyword", 5: "title.function" }),
        sequence([/\bsingular\b/, /\s+/, /\bcap\b/, /\s+/, UPPER], { 1: "keyword", 3: "keyword", 5: "title.class" }),
        sequence([/\brec\b/, /\s+/, /(?=(?:fn|Self)\b)/], { 1: "keyword" }),
        sequence([/\bconsume\b/, /\s+/, /[a-z_][A-Za-z0-9_]*(?=\s*:)/], { 1: "keyword" }),
        sequence([/\b(cap|data|codata|effect|type)\b/, /\s+/, UPPER], { 1: "keyword", 3: "title.class" }),
        sequence([/\bassume\b/, /\s+/, /\bprop\b/, /\s+/, LOWER], { 1: "keyword", 3: "keyword", 5: "title.function" }),
        sequence([/\bprop\b/, /\s+/, LOWER], { 1: "keyword", 3: "title.function" }),
        sequence([/\b[A-Z][A-Za-z0-9_]*\b/, /\s+/, /\bsatisfies\b/, /\s+/, UPPER], { 1: "title.class", 3: "keyword", 5: "title.class" }),
        sequence([/\buse\b/, /\s+/, /[a-z_][A-Za-z0-9_.]*/], { 1: "keyword", 3: "title.class" }),
        sequence([/\bfn\b/, /\s+/, LOWER], { 1: "keyword", 3: "title.function" }),
        sequence([/\bfip\b/, /\s*\(\s*/, /strict/, /\s*\)/], { 1: "keyword", 3: "keyword" }),
        sequence([/\bfip\b/, /\s*\(\s*/, /\d[\d_]*/, /\s*\)/], { 1: "keyword", 3: "number" }),
        sequence([/\./, /\s*/, LOWER], { 1: "punctuation", 3: "property" }),
        FUNCTION_CALL,
      ],
    };
    HOLE.contains = BRACES.contains = [BRACES, ...language.contains];
    return language;
  };
});
