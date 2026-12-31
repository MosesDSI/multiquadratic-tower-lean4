# Universal $k$-Generator Multiquadratic Ordered-Field Tower in Zero-Axiom Lean 4

[![8-Gate Zero-Axiom Audit](https://github.com/MosesDSI/multiquadratic-tower-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/MosesDSI/multiquadratic-tower-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25770167.svg)](https://doi.org/10.5281/zenodo.25770167)

**Self-contained, zero-Mathlib, zero-axiom Lean 4 (`v4.33.1`) formalization** of the universal $k$-generator multiquadratic ordered-field tower $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_k})$ (`MultiQuad ds hind`), constructed inductively from pure additive `Nat` arithmetic—with **zero `propext`**, **zero `Classical.choice`**, **zero `Quot.sound`**, **zero `sorry`**, **zero `ℝ`**, and **zero truncating `Nat` subtraction, division, or modulo (`NatOps`)** across the **entire transitive dependency closure** (including Lean core `Init`).

- **Kernel footprint:** **`1,177` target constants (`1,340` total transitive closure including `163` `Init` constants across `5` `Init` modules) · `0` axioms (`[]`) · `0` transitive `NatOps` · `0` lexical hits**
- **Statement & TCB audit:** [`STATEMENT_AUDIT.md`](STATEMENT_AUDIT.md) (verbatim Lean 4 signatures, mathematical translations, TCB & setoid disclosures)
- **Zero-custom-tool stock-Lean check:** `lake env lean --trust=0 RefereeCheck.lean` (re-typechecks all `.olean` modules at zero trust and runs native `#check` + `#print axioms` on all 29 headline theorems & controls)

---

## Series Map (4-Volume Lean 4 Architecture)

| Volume | Repository | Scope & Footprint | How It Connects |
|---|---|---|---|
| **0. Umbrella Monograph** | [`MosesDSI/primitive-reflexivity-lean4`](https://github.com/MosesDSI/primitive-reflexivity-lean4) | Broad Primitive Reflexivity paper formalization (Lean 4 + Mathlib) | Originating discrete-first framework, Wave-Trap `(30, 33)` architecture, and initial `OrderObstruction.lean` ($\mathbb{Q}(\sqrt{2})$). |
| **1. Concrete 2D/4D Baseline** | [`MosesDSI/ordered-rational-pairs-lean4`](https://github.com/MosesDSI/ordered-rational-pairs-lean4) ([DOI `10.5281/zenodo.25766605`](https://doi.org/10.5281/zenodo.25766605)) | Explicit 2D `QPair` $\mathbb{Q}(\sqrt{d})$ & 4D `QQuad` $\mathbb{Q}(\sqrt{30},\sqrt{33})$ (`978` consts, `0` axioms, `0` `NatOps`, 6 gates) | Isolates the zero-axiom core from Volume 0 with explicit formulas, `N4` decidability, $V_4$ symmetry, and 4D $\not\to$ 2D $\not\to$ 1D obstructions. Best hands-on entry point. |
| **2. Universal $k$-Generator Tower *(this repo)*** | **`MosesDSI/multiquadratic-tower-lean4`** ([DOI `10.5281/zenodo.25770167`](https://doi.org/10.5281/zenodo.25770167)) | Universal inductive tower $\mathbb{Q}(\sqrt{d_1},\dots,\sqrt{d_k})$ (`1,177` target / `1,340` transitive consts, `0` axioms, `0` transitive `NatOps`, **8 gates**) | Generalizes Volume 1 for all $k \ge 1$ via `OrderedSetoidField` + `QExt`, Besicovitch induction, $(\mathbb{Z}/2)^k$ Galois group, stronger $\mathbb{Q}$-anchored obstruction (8D `[2,3,5]` & `[30,33]`), and hardened 8-gate audit. |
| **3. Continuum Obstructions vs. Discrete Resolution** | [`MosesDSI/continuum-obstruction-lean4`](https://github.com/MosesDSI/continuum-obstruction-lean4) ([DOI `10.5281/zenodo.25772118`](https://doi.org/10.5281/zenodo.25772118)) | Zero-axiom Brouwerian obstructions (`LPO`/`LLPO`/`WLPO`) vs. discrete measurement gap, cut resolution & norm-$1$ Pell contraction (`1,132` target / `1,267` transitive consts, `0` axioms, `0` transitive `NatOps`, **8 gates**) | Proves directly in the kernel *why* continuous-first order, IVT, and LUB completeness cannot pass without non-constructive axioms, contrasted side by side with zero-axiom discrete resolution & non-equilibrium norm conservation. |

---

## 1. What This Repository Proves Universally (For Every $k \ge 1$)

Instead of hand-duplicating order and density proofs at $k = 1$ (`QPair`) and $k = 2$ (`QQuad`), this package abstracts the quadratic extension step **once** over a universe-0 `OrderedSetoidField` interface and iterates it inductively over arbitrary generator lists `ds : List Nat`:

1. **Single Parametric Quadratic Extension (`OrderedSetoidField` + `QExt`):**
   - For any `F : OrderedSetoidField` and any `d : Nat` with `F.NoFieldSqrt d`, `QExt F d hnd : OrderedSetoidField` proves field laws, 3-branch polynomial norm dominance (`dominance_mul_lt`, `pos_add`, `mul_pos`), exact Boolean order decidability (`posBool`/`ltBool` + soundness), constructive density over `F` and `QRat`, Cantor countability preservation (`encode_inj`), Besicovitch lifting (`noFieldSqrt_lift`), and sign-flip automorphism lifting (`FieldAuto`/`liftAuto`) once for all depths.
2. **Universal $2^k$-Dimensional Tower & Exact $(\mathbb{Z}/2)^k$ Galois Group (`MultiQuad`):**
   - Bundled Besicovitch induction (`NonemptySubprod`, `IndepList`, `buildTower`, `MultiQuad ds hind`) builds $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_k})$ for any multiplicatively independent list `ds`.
   - Arbitrary-index generator access and deletion (`ListIdx`, `genOfIdx`, `removeIdx`, `noFieldSqrt_removeIdx`).
   - Exact $(\mathbb{Z}/2)^k$ sign-flip Galois group (`SignMask`, `enumMasks_length = 2^k`, XOR homomorphism `galoisAuto_comp`, `galoisAuto_involutive`, `galoisAuto_comm`, `galoisAuto_injective`), plus the universal **Phantom Middle** (`phantomMiddle_flips_gen`, `phantomMiddle_fixes_pair_prod`).
3. **Stronger Universal $\mathbb{Q}$-Anchored Monotone Obstruction (`TowerObstruction`):**
   - `no_qrat_anchored_monotone_of_missing_sqrt`: whenever `K_full` contains a positive $\sqrt{d}$ and `K_sub.NoFieldSqrt d`, **no** weakly monotone, $\mathbb{Q}$-anchored map `r : K_full.K → K_sub.K` exists.
   - Immediate universal corollaries:
     - $2^k \not\to 2^{k-1}$ on the top step (`multiQuad_no_order_retraction_step`) and along **any** dropped generator $d_i$ (`multiQuad_no_qrat_anchored_collapse_dropAny`),
     - $2^k \not\to 1$ onto $\mathbb{Q}$ (`multiQuad_no_order_retraction_to_QRat`),
     - Cross-field incomparability (`multiQuad_no_cross_monotone`, instantiated as $\mathbb{Q}(\sqrt{30}) \not\leftrightarrow \mathbb{Q}(\sqrt{33})$),
     - Constructive bare-set Cantor countability at every depth $k$ (`multiQuad_countable_injection_into_QRat`).
4. **Zero-`NatOps` Prime Descent (`M = 2, 3, 5`) & Concrete Instantiations:**
   - Generic additive descent (`noRatSqrt_of_prime_descent`) instantiates `[2]` (2D), `[2, 3]` (4D), live Wave-Trap `[30, 33]` (4D + mutual $\mathbb{Q}(\sqrt{30}) \not\leftrightarrow \mathbb{Q}(\sqrt{33})$ obstruction), and **8D** $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$ (`Q_2_3_5`: blocked from collapsing to any of its three 4D subfields or to $\mathbb{Q}$, with `8` distinct Galois automorphisms), plus 3 load-bearing negative controls (`density_needed`, `ext_retract_needed`, `ext_mono_needed`).

---

## 2. Direct Map to Headline Theorems (Click Straight Into Lean)

| Result | Lean Identifier | Module & Line |
|---|---|---|
| Additive `Nat` algebra & signed pairs `DZ` | `NatLe`, `NatLt`, `DZ` | [`Core.lean#L436`](MultiquadraticTower/Core.lean#L436) |
| Setoid unreduced rationals (zero `Quot`) | `QRat` | [`QRat.lean#L34`](MultiquadraticTower/QRat.lean#L34) |
| Universe-0 field interface & bisection | `OrderedSetoidField`, `NoFieldSqrt`, `NoRatSqrt`, `bisect` | [`OrderedSetoidField.lean#L86`](MultiquadraticTower/OrderedSetoidField.lean#L86), [`#L139`](MultiquadraticTower/OrderedSetoidField.lean#L139), [`#L671`](MultiquadraticTower/OrderedSetoidField.lean#L671), [`#L740`](MultiquadraticTower/OrderedSetoidField.lean#L740) |
| Parametric quadratic extension & dominance | `ExtPair`, `Pos`, `dominance_mul_lt`, `QExt` | [`QExt.lean#L20`](MultiquadraticTower/QExt.lean#L20), [`#L304`](MultiquadraticTower/QExt.lean#L304), [`#L390`](MultiquadraticTower/QExt.lean#L390), [`#L1329`](MultiquadraticTower/QExt.lean#L1329) |
| Besicovitch lifting & automorphism lift | `noFieldSqrt_lift`, `FieldAuto`, `liftAuto` | [`QExt.lean#L1395`](MultiquadraticTower/QExt.lean#L1395), [`#L1435`](MultiquadraticTower/QExt.lean#L1435), [`#L1529`](MultiquadraticTower/QExt.lean#L1529) |
| Universal $k$-generator tower | `NonemptySubprod`, `IndepList`, `buildTower`, `MultiQuad` | [`MultiQuad.lean#L24`](MultiquadraticTower/MultiQuad.lean#L24), [`#L31`](MultiquadraticTower/MultiQuad.lean#L31), [`#L100`](MultiquadraticTower/MultiQuad.lean#L100), [`#L118`](MultiquadraticTower/MultiQuad.lean#L118) |
| Arbitrary generator access & deletion | `ListIdx`, `removeIdx`, `noFieldSqrt_removeIdx`, `genOfIdx` | [`MultiQuad.lean#L174`](MultiquadraticTower/MultiQuad.lean#L174), [`#L178`](MultiquadraticTower/MultiQuad.lean#L178), [`#L215`](MultiquadraticTower/MultiQuad.lean#L215), [`#L221`](MultiquadraticTower/MultiQuad.lean#L221) |
| Exact $(\mathbb{Z}/2)^k$ Galois group & Phantom Middle | `SignMask`, `enumMasks_length`, `galoisAuto_comp`, `_injective`, `phantomMiddle_flips_gen`, `_fixes_pair_prod` | [`MultiQuad.lean#L266`](MultiquadraticTower/MultiQuad.lean#L266), [`#L367`](MultiquadraticTower/MultiQuad.lean#L367), [`#L409`](MultiquadraticTower/MultiQuad.lean#L409), [`#L480`](MultiquadraticTower/MultiQuad.lean#L480), [`#L512`](MultiquadraticTower/MultiQuad.lean#L512), [`#L521`](MultiquadraticTower/MultiQuad.lean#L521) |
| Master $\mathbb{Q}$-anchored monotone obstruction | `qext_no_order_retraction`, `no_qrat_anchored_monotone_of_missing_sqrt` | [`TowerObstruction.lean#L97`](MultiquadraticTower/TowerObstruction.lean#L97), [`#L123`](MultiquadraticTower/TowerObstruction.lean#L123) |
| Universal $2^k$ collapse & countability laws | `multiQuad_no_order_retraction_step`, `_dropAny`, `_to_QRat`, `_no_cross_monotone`, `_countable_injection_into_QRat` | [`TowerObstruction.lean#L304`](MultiquadraticTower/TowerObstruction.lean#L304), [`#L315`](MultiquadraticTower/TowerObstruction.lean#L315), [`#L333`](MultiquadraticTower/TowerObstruction.lean#L333), [`#L348`](MultiquadraticTower/TowerObstruction.lean#L348), [`#L365`](MultiquadraticTower/TowerObstruction.lean#L365) |
| Prime descent & `[30, 33]` / 8D `[2, 3, 5]` | `noRatSqrt_of_prime_descent`, `Q_30_33`, `Q_2_3_5`, `no_cross_Q30_to_Q33`, `no_collapse_8D_to_4D_drop2/3/5`, `galois_2_3_5_card` | [`TowerObstruction.lean#L432`](MultiquadraticTower/TowerObstruction.lean#L432), [`#L745`](MultiquadraticTower/TowerObstruction.lean#L745), [`#L748`](MultiquadraticTower/TowerObstruction.lean#L748), [`#L750`](MultiquadraticTower/TowerObstruction.lean#L750), [`#L764`](MultiquadraticTower/TowerObstruction.lean#L764), [`#L812`](MultiquadraticTower/TowerObstruction.lean#L812) |
| Load-bearing negative controls | `density_needed`, `ext_retract_needed`, `ext_mono_needed` | [`TowerObstruction.lean#L819`](MultiquadraticTower/TowerObstruction.lean#L819), [`#L838`](MultiquadraticTower/TowerObstruction.lean#L838), [`#L845`](MultiquadraticTower/TowerObstruction.lean#L845) |

---

## 3. Clean-Room Verification (8 Automated Gates + Stock-Lean Referee Check)

### Fastest Stock-Lean Check (Zero Custom Tools)
```bash
lake build && lake env lean --trust=0 RefereeCheck.lean
```

### Full 8-Gate Clean-Room Audit
- **Linux / macOS:** `./verify_all.sh`
- **Windows (PowerShell):** `.\verify_all.ps1`

| Gate | Command / Script | Verified Result |
|---|---|---|
| **0. Integrity** | SHA-256 check vs. [`MANIFEST_SHA256.txt`](MANIFEST_SHA256.txt) | All immutable `.lean` & config files match |
| **1. Clean Build** | Delete `.lake`, `lake build -v` | `exit 0`, `8/8` jobs, `0` errors, `0` warnings ([`out/01_build.txt`](out/01_build.txt)) |
| **2. Diagnostics** | `lake env lean` on each module | `exit 0`, `0` diagnostics on all `6` files ([`out/02_diagnostics.txt`](out/02_diagnostics.txt)) |
| **3. Kernel Axioms** | [`AuditTower.lean`](AuditTower.lean) (`collectAxioms` over every constant) | **`1,177` constants, `0` with axioms** ([`out/03_kernel_audit.txt`](out/03_kernel_audit.txt)) |
| **4. Axiom Control** | [`AuditControl.lean`](AuditControl.lean) | Flags `Classical.em`, `funext`, `Nat.add_right_cancel` ([`out/04_kernel_control.txt`](out/04_kernel_control.txt)) |
| **5. Lexical Hygiene** | [`tools/zero_axiom_hygiene.py`](tools/zero_axiom_hygiene.py) `--selftest` + scan | Selftest `14/14 PASS`; all 6 modules + `AuditTower.lean` + `RefereeCheck.lean` `FORBIDDEN=0 MACRO=0 REVIEW=0` ([`out/05_lexical.txt`](out/05_lexical.txt)) |
| **6. Kernel `NatOps`** | [`tools/zero_axiom_natops.py`](tools/zero_axiom_natops.py) on [`NatOpsControl.lean`](NatOpsControl.lean) + 6 modules (no `--allow`) | Positive control flags `HSub.hSub` (`exit 1`); all 6 modules **`1,177` scanned, `0` unallowed** ([`out/06_natops.txt`](out/06_natops.txt)) |
| **7. Zero-Trust Referee Replay** | `lake env lean --trust=0` [`RefereeCheck.lean`](RefereeCheck.lean) | Full `.olean` zero-trust kernel replay + native `#print axioms` on all 29 headline theorems/controls: **`0` axioms** ([`out/07_referee_check.txt`](out/07_referee_check.txt)) |
| **8. Transitive Closure Audit** | [`AuditClosure.lean`](AuditClosure.lean) | Full BFS over `1,340` reachable constants (`1,177` target + `163` `Init` across `5` `Init` modules): **`0` transitive axioms, `0` transitive `NatOps`** ([`out/08_transitive_closure.txt`](out/08_transitive_closure.txt)) |

> **TCB & External Checker Transparency:** "`0` axioms (`[]`)" means zero external axioms beyond Lean 4's core type theory (CIC) and the Lean 4 `v4.33.1` kernel. External `leanprover/lean4checker` currently tracks `v4.29.0-rc8` (not yet `v4.33.1`), so zero-trust `.olean` replay is executed via Lean 4's built-in `--trust=0` flag in Gate 7. See [`STATEMENT_AUDIT.md`](STATEMENT_AUDIT.md) for full details.

---

## 4. Authorship, Contributors & Verification Statement

- **Author & Principal Investigator:** **Jonathon Pearson (`MosesDSI`)** — conceived and directed the discrete-first ordered-pair / multiquadratic tower architecture without $\mathbb{R}$ or `Quot`, the countable-vs-order collapse obstruction framing, the universal $(\mathbb{Z}/2)^k$ Phantom Middle symmetry, and the 8-gate zero-axiom / zero-`NatOps` clean-room audit standard.
- **Formalization Contributor:** **Google Gemini (via Antigravity)** — Lean 4 (`v4.33.1`) proof engineering across all 6 modules, negative controls, and hardened 8-gate clean-room audit automation. See [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md).
- **Ground truth:** No claim relies on trust in an AI or in prose. Every one of the `1,177` constants and the full `1,340`-constant transitive closure is checked directly by the Lean 4 `v4.33.1` kernel with empty axiom footprint (`[]`) and zero transitive `NatOps`, reproducible from scratch via `./verify_all.sh`, `.\verify_all.ps1`, or stock `lake env lean --trust=0 RefereeCheck.lean`.

## License
[MIT](LICENSE)
