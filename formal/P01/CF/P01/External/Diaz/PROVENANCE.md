# Diaz transcendence proof import

Source: https://github.com/carlok/diaz-modulus-lean

Snapshot: `f5b4d6ccb965179f5aada376558c99da4d59691a`.

License: Apache-2.0; the unmodified upstream license is included as `LICENSE`.
All upstream attribution and theorem namespaces are retained in the Lean sources.
The complete original source texts are preserved in `provenance/upstream-sources.json.gz`.
`provenance/manifest.json` records upstream Git blob hashes, SHA-256 hashes,
local hashes and exact adaptations for each of the 36 proof modules.

## Scope and adaptations

Only the local import closure of `Diaz.Mirror.baker_two_logs` is included.
It contains 36 upstream modules and 6861 original physical source lines.
Imports `Diaz.*` are relocated to `CF.P01.External.Diaz.*`; theorem namespaces
and declarations retain their upstream names. One historical comment in
`Axioms.lean` replaces the word `axiom` with `postulate` because the existing
project source validator scans comments as well as executable Lean tokens.
Any further compatibility changes are recorded exactly by the manifest generator.

The upstream snapshot uses Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (v4.35.0).
This port targets unchanged Lean 4.35.0 and Mathlib
`f0b4c8150aa0dbc758aff1291410c5ae335aff3a`.
The historical filename `Axioms.lean` is preserved; the relevant declarations
in that file have proofs. The local endpoint audit is recorded separately.

The upstream CI and audit for the pinned snapshot are at
https://github.com/carlok/diaz-modulus-lean/actions/runs/41452658052
(job 125301417458). They do not substitute for the local compatibility check.

## Local compatibility verification (2026-11-07)

All 36 modules compiled successfully on the unchanged target Lean and Mathlib
pins. No API changes or proof edits were required. The exact local types of
`Diaz.hermite_lindemann`, `Transcendence.baker_linear_forms_in_logarithms` and
`Diaz.baker_two_logs` were checked. Each endpoint depends only on `propext`,
`Classical.choice` and `Quot.sound`. Runtime scripts, complete compiler logs
and the endpoint audit output are retained separately in the A17 technical
evidence bundle; they are not source dependencies of this import.
