# Theorem Statement & Trusted Computing Base (TCB) Audit

This document exists to answer the central referee question in formal verification:

> **Are the exact mathematical claims stated in prose the exact propositions checked by the Lean 4 kernel?**

Every definition and theorem signature below is copied verbatim from the audited `.lean` source files in `MultiquadraticTower/`, alongside its exact mathematical meaning and any structural nuances.

---

## 1. Trusted Computing Base (TCB) & Scope Disclosures

1. **What "`0` axioms (`[]`)" means:**
   - Every constant in the `1,177`-constant library has an empty axiom footprint (`[]`) under both `Lean.collectAxioms` (`AuditTower.lean`) and stock Lean's `#print axioms` (`RefereeCheck.lean`).
   - It does **not** mean "no logical foundations." It means **zero external axioms** (`propext`, `Classical.choice`, `Quot.sound`, `sorryAx`) beyond Lean 4's core Dependent Type Theory (Calculus of Inductive Constructions with universe hierarchy and inductive types) and the Lean 4 `v4.33.1` kernel implementation.
   - To eliminate `.olean` cache trust on `v4.33.1`, Gate 7 runs `lake env lean --trust=0 RefereeCheck.lean`, forcing the Lean kernel to re-typecheck every imported module from scratch. *(Note on `leanprover/lean4checker`: as of `2026-12-29`, `lean4checker`'s latest upstream release/master tracks `v4.29.0-rc8` rather than `v4.33.1`, so zero-trust replay is performed via Lean 4's built-in `--trust=0` flag rather than a mismatched external binary.)*
2. **Complete transitive closure (including `Init`):**
   - `AuditClosure.lean` performs a full BFS walk over types and proof bodies starting from all `1,177` target constants and descending into Lean's core library.
   - Total reachable universe: **`1,340` constants** (`1,177` target + `163` core `Init` constants across strictly `5` `Init` modules: `Init.Core`, `Init.Data.Bool`, `Init.Data.Nat.Basic`, `Init.Prelude`, `Init.SizeOf`).
   - **`TRANSITIVE_AXIOM_HITS: 0`** and **`TRANSITIVE_NATOP_HITS: 0`** (no `Nat.sub`, `Nat.div`, `Nat.mod`, `Nat.pred`, `HSub`, `HDiv`, `HMod`, `Sub`, `Div`, or `Mod` anywhere in the `1,340`-constant transitive closure—not even inside `Init`).
3. **Setoid equivalence vs. quotient types (`Quot.sound`):**
   - Because `Quot.sound` is excluded, `DZ`, `QRat`, `ExtPair`, and `(MultiQuad ds).K` are **unreduced setoid representations** equipped with explicit congruence relations (`eq`), verified to satisfy reflexive, symmetric, transitive, and ring/order congruence laws.
   - **Why obstruction theorems are *stronger* under setoids + weak monotonicity:** In `qext_no_order_retraction`, `no_qrat_anchored_monotone_of_missing_sqrt`, and all `multiQuad_no_*` corollaries, `r : K_full.K → K_sub.K` ranges over **all** raw Lean functions (not even required to respect `K_full.eq`!) and monotonicity is **weak** (`lt → le`, permitting ties). Proving `¬ ∃ r` for this larger class of functions is strictly stronger than blocking only quotient-respecting or strictly monotone maps.
   - **Honest countability disclosure:** Conversely, `multiQuad_countable_injection_into_QRat` constructs an injection `f : (MultiQuad ds hind).K → QRat` satisfying `QRat.eq (f x) (f y) → x = y` on **raw representations** (two equivalent unreduced representations such as `1/2` and `2/4` receive distinct codes). In mathematics, countability of raw representations immediately implies countability of the quotient set of equivalence classes, without needing `Quot.sound` or `Nat.div`/`gcd`.

---

## 2. Core Definitions (Verbatim Lean 4 Signatures)

### 2.1 Difference-Pair Integers & Unreduced Rationals
- **`DZ`** ([`Core.lean#L436`](MultiquadraticTower/Core.lean#L436)):
  ```lean
  structure DZ where
    p : Nat
    m : Nat
  ```
  *Meaning:* Signed integer $p - m$ represented purely by additive `Nat` pairs (`DZ.eq x y := x.p + y.m = y.p + x.m`).
- **`QRat`** ([`QRat.lean#L34`](MultiquadraticTower/QRat.lean#L34)):
  ```lean
  structure QRat where
    num : DZ
    denPred : Nat
  ```
  *Meaning:* Unreduced rational $\mathrm{num} / (\mathrm{denPred} + 1)$ with strictly positive denominator by construction (`den := denPred + 1`), zero `Quot`, zero `gcd`/`div`.

### 2.2 Universe-0 `OrderedSetoidField` Interface & `NoFieldSqrt`
- **`OrderedSetoidField`** ([`OrderedSetoidField.lean#L86`](MultiquadraticTower/OrderedSetoidField.lean#L86)):
  ```lean
  structure OrderedSetoidField where
    K : Type
    eq : K → K → Prop
    zero : K; one : K
    add : K → K → K; neg : K → K; mul : K → K → K; inv : K → K
    lt : K → K → Prop
    ltBool : K → K → Bool
    ofQRat : QRat → K
    encode : K → Nat
    -- plus full setoid equivalence, ring/field congruence & axioms, mul_inv_cancel,
    -- strict total order (lt_irrefl, lt_trans, trichotomy), add_lt_add_left, mul_pos,
    -- zero_lt_one, ltBool_true_iff, ofQRat homomorphism & order-embedding laws,
    -- dense_qrat : ∀ x y : K, lt x y → ∃ q : QRat, lt x (ofQRat q) ∧ lt (ofQRat q) y,
    -- encode_inj : ∀ {x y : K}, encode x = encode y → x = y
  ```
  *Meaning:* A constructively dense, countable-carrier, decidably totally ordered setoid field extending $\mathbb{Q}$, living in universe `Type 0` so arbitrary inductive depth requires zero universe polymorphism.
- **`NoFieldSqrt`** ([`OrderedSetoidField.lean#L139`](MultiquadraticTower/OrderedSetoidField.lean#L139)):
  ```lean
  def NoFieldSqrt (F : OrderedSetoidField) (d : Nat) : Prop :=
    ∀ x : F.K, ¬ F.eq (F.mul x x) (F.ofNat d)
  ```
  *Meaning:* $d$ is not a square in the field $F$ ($\sqrt{d} \notin F$).

### 2.3 Single Parametric Extension `QExt` & Polynomial Norm-Dominance Order
- **`ExtPair`** ([`QExt.lean#L20`](MultiquadraticTower/QExt.lean#L20)) & **`ExtPair.Pos`** ([`QExt.lean#L304`](MultiquadraticTower/QExt.lean#L304)):
  ```lean
  structure ExtPair (K : Type) where
    u : K
    v : K

  def Pos (d : Nat) (x : ExtPair F.K) : Prop :=
    (F.nonneg x.u ∧ F.nonneg x.v ∧ (F.Pos x.u ∨ F.Pos x.v))
    ∨ (F.Pos x.u ∧ F.lt x.v F.zero ∧
        F.lt (F.mul (F.ofNat d) (F.mul x.v x.v)) (F.mul x.u x.u))
    ∨ (F.lt x.u F.zero ∧ F.Pos x.v ∧
        F.lt (F.mul x.u x.u) (F.mul (F.ofNat d) (F.mul x.v x.v)))
  ```
  *Meaning:* $u + v\sqrt{d} > 0$ defined purely by exact algebraic norm comparison ($u^2 > d v^2$ vs. $u^2 < d v^2$) with zero real numbers or roots.
- **`QExt`** ([`QExt.lean#L1329`](MultiquadraticTower/QExt.lean#L1329)):
  ```lean
  def QExt (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d) : OrderedSetoidField
  ```
  *Meaning:* Constructs the quadratic ordered-field extension $F(\sqrt{d})$ as an `OrderedSetoidField` (complete with `ltBool`, `dense_qrat`, and `encode_inj`) for any `F` and any `d` with $\sqrt{d} \notin F$.

### 2.4 Besicovitch Independence & Universal $k$-Generator Tower `MultiQuad`
- **`NonemptySubprod`** ([`MultiQuad.lean#L24`](MultiquadraticTower/MultiQuad.lean#L24)) & **`IndepList`** ([`MultiQuad.lean#L31`](MultiquadraticTower/MultiQuad.lean#L31)):
  ```lean
  inductive NonemptySubprod : List Nat → Nat → Prop where
    | head (d : Nat) (ds : List Nat) : NonemptySubprod (d :: ds) d
    | skip (d : Nat) {ds : List Nat} {p : Nat} :
        NonemptySubprod ds p → NonemptySubprod (d :: ds) p
    | cons (d : Nat) {ds : List Nat} {p : Nat} :
        NonemptySubprod ds p → NonemptySubprod (d :: ds) (d * p)

  def IndepList (F : OrderedSetoidField) (ds : List Nat) : Prop :=
    ∀ p : Nat, NonemptySubprod ds p → F.NoFieldSqrt p
  ```
  *Meaning:* Every non-empty subproduct $\prod_{i \in S} d_i$ ($\emptyset \neq S \subseteq \{1, \dots, k\}$) is a non-square in $F$ — the exact multiplicative independence condition of Besicovitch's theorem.
- **`MultiQuad`** ([`MultiQuad.lean#L118`](MultiquadraticTower/MultiQuad.lean#L118)):
  ```lean
  def MultiQuad (ds : List Nat) (hind : IndepList QRatField ds) : OrderedSetoidField
  ```
  *Meaning:* Inductively constructs the $2^k$-dimensional decidable, dense, ordered field $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_k})$ for any independent generator list `ds`.

---

## 3. Headline Theorems & Negative Controls (Verbatim Signatures)

| # | Lean Identifier & Line | Verbatim Lean 4 Type Signature | Exact Mathematical Statement |
|---|---|---|---|
| 1 | `noFieldSqrt_lift` ([`QExt.lean#L1395`](MultiquadraticTower/QExt.lean#L1395)) | `∀ (F : OrderedSetoidField) {a b : Nat} (hna : F.NoFieldSqrt a), F.NoFieldSqrt b → F.NoFieldSqrt (a * b) → (QExt F a hna).NoFieldSqrt b` | If $\sqrt{a}, \sqrt{b}, \sqrt{ab} \notin F$, then $\sqrt{b} \notin F(\sqrt{a})$. |
| 2 | `noFieldSqrt_removeIdx` ([`MultiQuad.lean#L215`](MultiquadraticTower/MultiQuad.lean#L215)) | `∀ (F : OrderedSetoidField) {ds : List Nat} {d' : Nat} (hind : IndepList F ds) (idx : ListIdx ds d'), (MultiQuadOver F (removeIdx ds idx) (indepList_remove hind idx)).NoFieldSqrt d'` | Dropping *any* generator $d_i$ from an independent list leaves a $2^{k-1}$-D subfield in which $\sqrt{d_i}$ does not exist. |
| 3 | `enumMasks_length` ([`MultiQuad.lean#L367`](MultiquadraticTower/MultiQuad.lean#L367)) | `∀ ds : List Nat, (enumMasks ds).length = towerDim ds.length` | The sign-mask enumeration has exact cardinality $2^k$ (where `towerDim k = 2^k`). |
| 4 | `galoisAuto_comp` ([`MultiQuad.lean#L409`](MultiquadraticTower/MultiQuad.lean#L409)) | `FieldAuto.eq (compAuto (galoisAuto F hind m1) (galoisAuto F hind m2)) (galoisAuto F hind (maskXor m1 m2))` | Sign-flip automorphisms compose via bitwise XOR: homomorphism $(\mathbb{Z}/2)^k \to \mathrm{Aut}(K/F)$. |
| 5 | `galoisAuto_injective` ([`MultiQuad.lean#L480`](MultiquadraticTower/MultiQuad.lean#L480)) | `FieldAuto.eq (galoisAuto F hind m1) (galoisAuto F hind m2) → m1 = m2` | All $2^k$ automorphisms in $(\mathbb{Z}/2)^k$ are pairwise distinct on `MultiQuadOver F ds`. |
| 6 | `phantomMiddle_flips_gen` & `_fixes_pair_prod` ([`MultiQuad.lean#L512`](MultiquadraticTower/MultiQuad.lean#L512), [`#L521`](MultiquadraticTower/MultiQuad.lean#L521)) | `K.eq (σ.fn (genOfIdx i)) (K.neg (genOfIdx i))` and `K.eq (σ.fn (K.mul (genOfIdx i) (genOfIdx j))) (K.mul (genOfIdx i) (genOfIdx j))` | The all-`true` mask (`phantomMiddle`) negates every generator $\sqrt{d_i}$ while fixing every pairwise product $\sqrt{d_i}\sqrt{d_j}$. |
| 7 | `no_qrat_anchored_monotone_of_missing_sqrt` ([`TowerObstruction.lean#L123`](MultiquadraticTower/TowerObstruction.lean#L123)) | `K_full.Pos g → K_full.eq (K_full.mul g g) (K_full.ofNat d) → K_sub.NoFieldSqrt d → ¬ ∃ r : K_full.K → K_sub.K, (∀ x y, K_full.lt x y → K_sub.le (r x) (r y)) ∧ (∀ q : QRat, K_sub.eq (r (K_full.ofQRat q)) (K_sub.ofQRat q))` | **Master obstruction:** If $K_{\text{full}}$ contains $\sqrt{d} > 0$ and $\sqrt{d} \notin K_{\text{sub}}$, **no** weakly monotone, $\mathbb{Q}$-anchored map $r : K_{\text{full}} \to K_{\text{sub}}$ exists. |
| 8 | `multiQuad_no_order_retraction_step` ([`TowerObstruction.lean#L304`](MultiquadraticTower/TowerObstruction.lean#L304)) | `¬ ∃ r : (MultiQuad (d :: ds) hind).K → (MultiQuad ds htail).K, (∀ x y, lt x y → le (r x) (r y)) ∧ (∀ q, eq (r (embStep q)) q)` | Universal $2^k \not\to 2^{k-1}$ order-retraction impossibility on the top generator. |
| 9 | `multiQuad_no_qrat_anchored_collapse_dropAny` ([`TowerObstruction.lean#L315`](MultiquadraticTower/TowerObstruction.lean#L315)) | `¬ ∃ r : (MultiQuad ds hind).K → (MultiQuad (removeIdx ds idx) _).K, (∀ x y, lt x y → le (r x) (r y)) ∧ (∀ q : QRat, eq (r (ofQRat q)) (ofQRat q))` | Dropping *any* generator $d_i$ blocks even weakly monotone $\mathbb{Q}$-anchored collapse. |
| 10 | `multiQuad_no_order_retraction_to_QRat` ([`TowerObstruction.lean#L333`](MultiquadraticTower/TowerObstruction.lean#L333)) | `¬ ∃ r : (MultiQuad (d :: ds) hind).K → QRat, (∀ x y, lt x y → QRatField.le (r x) (r y)) ∧ (∀ q : QRat, QRat.eq (r (ofQRat q)) q)` | Universal $2^k \not\to 1$ collapse impossibility onto $\mathbb{Q}$ for every non-empty tower. |
| 11 | `multiQuad_no_cross_monotone` ([`TowerObstruction.lean#L348`](MultiquadraticTower/TowerObstruction.lean#L348)) | `IndepList QRatField (d' :: ds2) → ¬ ∃ r : (MultiQuad ds1 h1).K → (MultiQuad ds2 h2).K, ...` | Cross-field incomparability: instantiated for $\mathbb{Q}(\sqrt{30}) \not\leftrightarrow \mathbb{Q}(\sqrt{33})$ (`no_cross_Q30_to_Q33`, `no_cross_Q33_to_Q30`). |
| 12 | `multiQuad_countable_injection_into_QRat` ([`TowerObstruction.lean#L365`](MultiquadraticTower/TowerObstruction.lean#L365)) | `∃ f : (MultiQuad ds hind).K → QRat, ∀ x y, QRat.eq (f x) (f y) → x = y` | Constructive Cantor countability of raw representations at every depth $k$. |
| 13 | `no_collapse_8D_to_4D_drop2/3/5`, `no_collapse_8D_to_1D`, `galois_2_3_5_card` ([`TowerObstruction.lean#L764-L812`](MultiquadraticTower/TowerObstruction.lean#L764-L812)) | Instantiations on `Q_2_3_5 := MultiQuad [2, 3, 5] indepList_2_3_5` | Concrete 8D field $\mathbb{Q}(\sqrt{2},\sqrt{3},\sqrt{5})$: cannot collapse to any of its three 4D subfields or to $\mathbb{Q}$, with `(enumMasks [2, 3, 5]).length = 8`. |
| 14 | `density_needed`, `ext_retract_needed`, `ext_mono_needed` ([`TowerObstruction.lean#L819-L848`](MultiquadraticTower/TowerObstruction.lean#L819-L848)) | Explicit existential counterexamples dropping density, anchoring, or monotonicity | Proves all three hypotheses are strictly load-bearing: dropping any one permits collapse. |

---

## 4. How an Independent Reviewer Checks Everything in 5 Seconds (Zero Custom Scripts)

```bash
lake env lean --trust=0 RefereeCheck.lean
```

This single stock-Lean command re-typechecks all imported `.olean` modules from scratch (`--trust=0`), prints the exact elaborated type of every headline theorem and negative control (`#check`), and prints Lean's native kernel axiom report (`#print axioms`) for all 29 declarations—without executing any custom `#eval` or Python code.
