# Acknowledgments & Contributors

## Authorship

The mathematical ontology, discrete-first universal $k$-generator multiquadratic
tower architecture without $\mathbb{R}$ or `Quot`, universal $(\mathbb{Z}/2)^k$
Phantom Middle symmetry, countable-vs-order collapse obstruction framing, and
8-gate zero-axiom / zero-transitive-`NatOps` verification standard formalized in
this repository were authored and directed by **Jonathon Pearson** (`MosesDSI`).

## Contributors

- **Jonathon Pearson (`MosesDSI`)** — Author & Principal Investigator: conceptual
  foundations, mathematical framework, discrete-first constraints, and verification
  requirements.
- **Google Gemini (via Antigravity)** — Formalization Contributor: Lean 4 (`v4.33.1`,
  zero-Mathlib, zero-axiom, zero-transitive-`NatOps`) proof engineering across
  `Core.lean`, `QRat.lean`, `OrderedSetoidField.lean`, `QExt.lean`, `MultiQuad.lean`,
  and `TowerObstruction.lean`, plus the hardened 8-gate clean-room audit harness
  (`AuditTower.lean`, `AuditClosure.lean`, `RefereeCheck.lean`, `STATEMENT_AUDIT.md`,
  `VERIFICATION_RECORD.txt`, CI).

## Verification Scope

No claim relies on trust in an AI or in prose. Every one of the `1,177` target
constants and `1,340` transitive-closure constants is checked directly by the Lean 4
`v4.33.1` kernel (`--trust=0`) with empty axiom footprint (`[]`) and zero transitive
`NatOps`, reproducible from scratch via `./verify_all.sh`, `.\verify_all.ps1`, or
`lake env lean --trust=0 RefereeCheck.lean`.
