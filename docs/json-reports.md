# JSON property verdicts, effect summaries and cardinality

Use `--format json` with the [compiler commands](../README.md#available-commands-and-reports). Diagnostics go to standard error.

See the [report specification](../spec/reports.md) for command behavior and the
[documentation guide](README.md) for related examples and tests.

## Property Verdicts (`spec/properties.md` Rule P7.7.b)

Single-file (`compile -o`, `ship`, single-file check) and multi-file (`fixed <file>...`) runs share one schema:

```json
{
  "counts": {
    "proved": 1,
    "assumed": 1,
    "open": 0,
    "failed": 0
  },
  "files": [
    {
      "file": "path/to/file.fixed",
      "available": true,
      "require_proved": false,
      "counts": {
        "proved": 1,
        "assumed": 1,
        "open": 0,
        "failed": 0
      },
      "props": [
        {
          "name": "C.both",
          "location": { "file": "path/to/file.fixed", "line": 8, "column": 5 },
          "status": "assumed",
          "steps": 12,
          "dependencies": ["Pa.p", "Pb.p"]
        }
      ],
      "derived": [
        {
          "name": "Key.==",
          "location": { "file": "path/to/file.fixed", "line": 1, "column": 1 },
          "variant": "Key",
          "states": "a == b implies a.i == b.i"
        }
      ],
      "errors": []
    }
  ]
}
```

Key invariants:
- **Aggregate `counts`**: sums `proved`, `assumed`, `open`, `failed` (in fixed `PropStatus.values` order) across all files where `available` is `true`.
- **Unavailable vs. zero props**:
  - A file whose prover phase ran with zero props emits `"available": true`, `"counts": {"proved":0,"assumed":0,"open":0,"failed":0}`, `"props": []`, and its `"derived"` entries.
  - A file stopped in an earlier phase (parse/name/type/effect/pattern error before `Props`) emits `"available": false`, `"counts": null`, `"props": null`, `"derived": null`, and its error diagnostics in `"errors"`.
- **Per-prop optional fields**:
  - `"dependencies"`: sorted, deduplicated premise names — emitted **only when present** (`v.premises.nonEmpty`).
  - `"reason"`: emitted only for `Result.Open(reason, _)` when non-empty.
  - `"counterexample"`: emitted only when `v.counterexample` is non-empty (`failed` props).
- **`derived`**: what the derived `==` of each data type of the file states (`spec/properties.md` Rule P3.2.b), one entry for each variant with fields, in the order of the source. It holds by construction: it has no status, and `counts` leaves it out.
- **`--require-proved` & errors**: `require_proved` records `unit.requireProved`; `errors` lists error diagnostics deterministically with `{code, class, location, message}` (including `E102` class `11` and `E106` class `20`), while preserving `counts` and `props`.
- **Conditions**: a prop of a cap-generating function that names `Self` has no record in `props` and is in no count (`spec/properties.md` Rule P3.4.a).
- **Deterministic ordering**: `files` preserves CLI argument order; `props` sorts by `(location.file, span.start, span.end, name)`; `dependencies` sorts lexicographically; `errors` sorts by `(location, code, class, message)`.

## Effect Summary Tables (`spec/effects.md` Rule E3.6.e.4)

```json
{
  "file": "path/to/file.fixed",
  "functions": [
    {
      "function": "per",
      "location": { "file": "path/to/file.fixed", "line": 1, "column": 1 },
      "effects": [
        {
          "effect": "DivideByZero",
          "removable": true,
          "entries": [
            {
              "location": { "file": "path/to/file.fixed", "line": 1, "column": 47 },
              "obligation": "b#12 != 0"
            }
          ]
        }
      ]
    },
    {
      "function": "ap",
      "location": { "file": "path/to/file.fixed", "line": 2, "column": 1 },
      "effects": [
        {
          "effect": "Overflow",
          "removable": false,
          "entries": null
        }
      ]
    },
    {
      "function": "pure",
      "location": { "file": "path/to/file.fixed", "line": 3, "column": 1 },
      "effects": [],
      "result": "result == x#15"
    }
  ]
}
```

Key invariants:
- Returns `""` when `unit.typing` is `None` (early-phase parse failure), keeping stdout empty.
- When `unit.typing` is `Some`, always emits a valid JSON document (`functions: []` if the unit has no effect tables).
- Functions are filtered to the unit's own (`span.file.isEmpty`) and ordered deterministically by `(span.start, span.end, name, symbolId)`.
- Effects are sorted by `(name, symbolId)`; entries are sorted by `(file, span.start, span.end, obligation)`.
- `result` is omitted when `table.returned` is `None`.

## Cardinality (Rule RP4.4)

`fixed compile <file> --explain-cardinality --format json` returns a single object with `data` and `signatures` arrays. Standalone files report top-level functions except capability generators. For example, a function from `bool` to `bool` has four possible input-output tables.

Each entry has a name, type parameters, a rendered count and an `upper_bound` flag. Check this flag before treating a count as exact. A closed count has integer coefficients named `eps0`, `omega_n`, `omega` and `finite`. A symbolic count has `coefficients: null`. Large powers may remain symbolic to bound computation.

A signature also includes its type and a `parametric` field. This is an integer when the finite parametric count is known, `"law-bounded"` for bounds that constrain the available observations, or `null` when no count is supplied. See [the cardinality rules](../spec/reports.md#4-cardinality) for the meaning of the coefficients.
