import MultiquadraticTower.MultiQuad

/-!
  MultiquadraticTower.TowerObstruction —
  Universal order-retraction and Q-anchored monotone collapse obstructions
  across the entire k-generator multiquadratic tower Q(sqrt(d_1), ..., sqrt(d_k)).

  Proves (at 0 axioms, 0 Mathlib, 0 NatOps):
  1. Abstract retraction obstruction (retraction_is_identity, no_retraction_if_gap)
     and parametric single-step non-collapsibility (qext_no_order_retraction).
  2. Universal Q-anchored monotone obstruction (no_qrat_anchored_monotone_of_missing_sqrt):
     whenever K_full contains sqrt(d) and K_sub satisfies NoFieldSqrt d, NO monotone
     Q-anchored map K_full.K -> K_sub.K exists.
  3. Universal tower corollaries for arbitrary k >= 1:
     - 2^k does not collapse to 2^(k-1) (multiQuad_no_order_retraction_step)
     - drop ANY generator d_i (multiQuad_no_qrat_anchored_collapse_dropAny)
     - 2^k does not collapse to 1 (multiQuad_no_order_retraction_to_QRat)
     - cross-field incomparability (multiQuad_no_cross_monotone)
     - constructive Cantor countability at EVERY depth k (multiQuad_countable_injection_into_QRat)
  4. Zero-axiom, zero-NatOps prime descent (M = 2, 3, 5) instantiating:
     - k = 1: [2] (2D)
     - k = 2: [2, 3] (4D) and [30, 33] (4D live Wave-Trap carrier + mutual Q(sqrt 30) <-> Q(sqrt 33) obstruction)
     - k = 3: [2, 3, 5] (8D ordered field: 8D to 4D blocked along all 3 drops, 8D to 1D blocked, 8 Galois automorphisms, Phantom Middle)
  5. Load-bearing negative controls (density_needed, ext_retract_needed, ext_mono_needed).
-/

namespace MultiquadraticTower

/-! ## Section 1: Abstract order-retraction obstruction (0 axioms) -/

theorem retraction_is_identity
    {Q X : Type}
    {ltQ eqQ : Q → Q → Prop}
    {ltX eqX : X → X → Prop}
    (emb : Q → X) (r : X → Q)
    (ltQ_irrefl : ∀ a, ¬ ltQ a a)
    (ltQ_congr : ∀ {a1 a2 b1 b2}, eqQ a1 a2 → eqQ b1 b2 → ltQ a1 b1 → ltQ a2 b2)
    (eqQ_refl : ∀ a, eqQ a a)
    (eqQ_symm : ∀ {a b}, eqQ a b → eqQ b a)
    (ltQ_trans : ∀ {a b c}, ltQ a b → ltQ b c → ltQ a c)
    (trichX : ∀ x y, ltX x y ∨ eqX x y ∨ ltX y x)
    (emb_lt : ∀ a b, ltQ a b ↔ ltX (emb a) (emb b))
    (dense : ∀ x y, ltX x y → ∃ q : Q, ltX x (emb q) ∧ ltX (emb q) y)
    (mono : ∀ x y, ltX x y → ltQ (r x) (r y) ∨ eqQ (r x) (r y))
    (retract : ∀ q, eqQ (r (emb q)) q) :
    ∀ x : X, eqX (emb (r x)) x := by
  intro x
  match trichX (emb (r x)) x with
  | Or.inr (Or.inl h) => exact h
  | Or.inl hlt =>
    let ⟨q, h1, h2⟩ := dense (emb (r x)) x hlt
    have hlt1 : ltQ (r x) q := (emb_lt (r x) q).mpr h1
    match mono (emb q) x h2 with
    | Or.inl hl =>
      have hq_lt : ltQ q (r x) := ltQ_congr (retract q) (eqQ_refl (r x)) hl
      exact False.elim (ltQ_irrefl (r x) (ltQ_trans hlt1 hq_lt))
    | Or.inr he =>
      have hbad : ltQ (r (emb q)) (r (emb q)) :=
        ltQ_congr (eqQ_symm he) (eqQ_symm (retract q)) hlt1
      exact False.elim (ltQ_irrefl (r (emb q)) hbad)
  | Or.inr (Or.inr hgt) =>
    let ⟨q, h1, h2⟩ := dense x (emb (r x)) hgt
    have hlt2 : ltQ q (r x) := (emb_lt q (r x)).mpr h2
    match mono x (emb q) h1 with
    | Or.inl hl =>
      have hlt_q : ltQ (r x) q := ltQ_congr (eqQ_refl (r x)) (retract q) hl
      exact False.elim (ltQ_irrefl (r x) (ltQ_trans hlt_q hlt2))
    | Or.inr he =>
      have hbad : ltQ (r (emb q)) (r (emb q)) :=
        ltQ_congr (eqQ_symm (retract q)) he hlt2
      exact False.elim (ltQ_irrefl (r (emb q)) hbad)

theorem no_retraction_if_gap
    {Q X : Type}
    {ltQ eqQ : Q → Q → Prop}
    {ltX eqX : X → X → Prop}
    (emb : Q → X)
    (ltQ_irrefl : ∀ a, ¬ ltQ a a)
    (ltQ_congr : ∀ {a1 a2 b1 b2}, eqQ a1 a2 → eqQ b1 b2 → ltQ a1 b1 → ltQ a2 b2)
    (eqQ_refl : ∀ a, eqQ a a)
    (eqQ_symm : ∀ {a b}, eqQ a b → eqQ b a)
    (ltQ_trans : ∀ {a b c}, ltQ a b → ltQ b c → ltQ a c)
    (trichX : ∀ x y, ltX x y ∨ eqX x y ∨ ltX y x)
    (emb_lt : ∀ a b, ltQ a b ↔ ltX (emb a) (emb b))
    (dense : ∀ x y, ltX x y → ∃ q : Q, ltX x (emb q) ∧ ltX (emb q) y)
    (g : X) (hgap : ∀ q : Q, ¬ eqX (emb q) g) :
    ¬ ∃ r : X → Q,
        (∀ x y, ltX x y → ltQ (r x) (r y) ∨ eqQ (r x) (r y)) ∧
        (∀ q, eqQ (r (emb q)) q) := by
  intro ⟨r, hmono, hret⟩
  exact hgap (r g)
    (retraction_is_identity emb r ltQ_irrefl ltQ_congr eqQ_refl eqQ_symm ltQ_trans
      trichX emb_lt dense hmono hret g)

/-- Parametric single-step non-collapsibility: for ANY OrderedSetoidField F and any d
    with F.NoFieldSqrt d, QExt F d cannot order-retract onto F. -/
theorem qext_no_order_retraction (F : OrderedSetoidField) {d : Nat} (hnd : F.NoFieldSqrt d) :
    ¬ ∃ r : (QExt F d hnd).K → F.K,
        (∀ x y, (QExt F d hnd).lt x y → F.le (r x) (r y)) ∧
        (∀ q : F.K, F.eq (r (ExtPair.emb F q)) q) := by
  refine no_retraction_if_gap (ExtPair.emb F)
    F.lt_irrefl F.lt_congr F.eq_refl F.eq_symm F.lt_trans
    (ExtPair.trichotomy F hnd) (ExtPair.emb_lt F d)
    (ExtPair.ext_dense_base F hnd) (ExtPair.gen F) ?_
  intro q hq
  exact F.pos_not_zero F.zero_lt_one (F.eq_symm hq.2)

/-! ## Section 2: Universal Q-anchored monotone collapse obstruction -/

theorem sq_sub_eq (F : OrderedSetoidField) (a b : F.K) :
    F.eq (F.mul (F.sub a b) (F.sub a b))
         (F.add (F.sub (F.mul a a) (F.mul (F.ofNat 2) (F.mul a b))) (F.mul b b)) := by
  have s1 := F.sq_add a (F.neg b)
  have s2 : F.eq (F.mul (F.ofNat 2) (F.mul a (F.neg b)))
                 (F.neg (F.mul (F.ofNat 2) (F.mul a b))) :=
    F.eq_trans (F.mul_congr (F.eq_refl _) (F.mul_neg a b)) (F.mul_neg (F.ofNat 2) (F.mul a b))
  have s3 := F.neg_mul_neg b b
  exact F.eq_trans s1 (F.add_congr (F.add_congr (F.eq_refl _) s2) s3)

/-- Universal Q-anchored monotone obstruction:
    if K_full contains a positive square root of d and K_sub satisfies NoFieldSqrt d,
    then NO monotone Q-anchored map r : K_full.K -> K_sub.K exists. -/
theorem no_qrat_anchored_monotone_of_missing_sqrt
    (K_full K_sub : OrderedSetoidField) {d : Nat}
    (g : K_full.K) (hg_pos : K_full.Pos g)
    (hg_sq : K_full.eq (K_full.mul g g) (K_full.ofNat d))
    (hnd_sub : K_sub.NoFieldSqrt d) :
    ¬ ∃ r : K_full.K → K_sub.K,
        (∀ x y : K_full.K, K_full.lt x y → K_sub.le (r x) (r y)) ∧
        (∀ q : QRat, K_sub.eq (r (K_full.ofQRat q)) (K_sub.ofQRat q)) := by
  intro ⟨r, hmono, hanchor⟩
  let y := r g
  -- Step 1: prove K_sub.Pos y using K_full.dense_qrat between 0 and g.
  have hy_pos : K_sub.Pos y := by
    let ⟨q0, h0q, hqg⟩ := K_full.dense_qrat K_full.zero g hg_pos
    have hq0_pos : QRat.pos q0 := (K_full.ofQRat_pos_iff q0).mp h0q
    have hq0_sub : K_sub.Pos (K_sub.ofQRat q0) := (K_sub.ofQRat_pos_iff q0).mpr hq0_pos
    have hle : K_sub.le (K_sub.ofQRat q0) y :=
      K_sub.le_congr (hanchor q0) (K_sub.eq_refl y) (hmono (K_full.ofQRat q0) g hqg)
    exact K_sub.lt_of_lt_of_le hq0_sub hle
  -- Step 2: trichotomy on y^2 vs d in K_sub.
  match K_sub.trichotomy (K_sub.mul y y) (K_sub.ofNat d) with
  | Or.inr (Or.inl heq) =>
    exact hnd_sub y heq
  | Or.inl hlt =>
    -- Case y^2 < d: let delta = d - y^2 > 0, denom = (2y + 1) + delta > 0, eps = delta / denom.
    let δ := K_sub.sub (K_sub.ofNat d) (K_sub.mul y y)
    have hδ : K_sub.Pos δ := (K_sub.lt_iff_pos_sub _ _).mp hlt
    let M := K_sub.add (K_sub.mul (K_sub.ofNat 2) y) K_sub.one
    have h2y : K_sub.Pos (K_sub.mul (K_sub.ofNat 2) y) :=
      K_sub.mul_pos (K_sub.ofNat_pos (nat_zero_lt_succ 1)) hy_pos
    have hM : K_sub.Pos M := K_sub.pos_add h2y K_sub.zero_lt_one
    let denom := K_sub.add M δ
    have hdenom : K_sub.Pos denom := K_sub.pos_add hM hδ
    have hdenom_ne : ¬ K_sub.eq denom K_sub.zero := K_sub.pos_not_zero hdenom
    have hinv_pos : K_sub.Pos (K_sub.inv denom) := K_sub.inv_pos hdenom
    let ε := K_sub.mul δ (K_sub.inv denom)
    have hε : K_sub.Pos ε := K_sub.mul_pos hδ hinv_pos
    -- 1. eps < 1 since delta < M + delta = denom.
    have hδ_lt_denom : K_sub.lt δ denom :=
      K_sub.lt_congr (K_sub.zero_add δ) (K_sub.eq_refl denom) (K_sub.add_lt_add_right δ hM)
    have hε_lt_1 : K_sub.lt ε K_sub.one :=
      K_sub.lt_congr (K_sub.eq_refl ε) (K_sub.mul_inv_cancel hdenom_ne)
        (K_sub.mul_lt_mul_of_pos_right hinv_pos hδ_lt_denom)
    -- 2. eps * eps < eps.
    have hε2_lt : K_sub.lt (K_sub.mul ε ε) ε :=
      K_sub.lt_congr (K_sub.eq_refl _) (K_sub.mul_one ε) (K_sub.mul_lt_mul_of_pos_left hε hε_lt_1)
    -- 3. M * eps < delta since M < M + delta = denom.
    have hM_lt_denom : K_sub.lt M denom :=
      K_sub.lt_congr (K_sub.add_zero M) (K_sub.eq_refl denom) (K_sub.add_lt_add_left M hδ)
    have hMε_lt_δ : K_sub.lt (K_sub.mul M ε) δ := by
      have s1 := K_sub.mul_lt_mul_of_pos_right hε hM_lt_denom
      have s2 : K_sub.eq (K_sub.mul denom ε) δ :=
        K_sub.eq_trans (K_sub.mul_left_comm denom δ (K_sub.inv denom))
          (K_sub.eq_trans (K_sub.mul_congr (K_sub.eq_refl δ) (K_sub.mul_inv_cancel hdenom_ne))
            (K_sub.mul_one δ))
      exact K_sub.lt_congr (K_sub.eq_refl _) s2 s1
    -- 4. 2*y*eps + eps^2 < 2*y*eps + eps = M*eps < delta.
    have hlin : K_sub.lt (K_sub.add (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)) (K_sub.mul ε ε))
                         δ := by
      have hstep1 := K_sub.add_lt_add_left (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)) hε2_lt
      have heqM : K_sub.eq (K_sub.add (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)) ε) (K_sub.mul M ε) :=
        K_sub.eq_symm (K_sub.eq_trans (K_sub.add_mul (K_sub.mul (K_sub.ofNat 2) y) K_sub.one ε)
          (K_sub.add_congr (K_sub.mul_assoc (K_sub.ofNat 2) y ε) (K_sub.one_mul ε)))
      exact K_sub.lt_trans (K_sub.lt_congr (K_sub.eq_refl _) heqM hstep1) hMε_lt_δ
    -- 5. (y + eps)^2 < y^2 + delta = d.
    have hsq_lt : K_sub.lt (K_sub.mul (K_sub.add y ε) (K_sub.add y ε)) (K_sub.ofNat d) := by
      have h1 := K_sub.add_lt_add_left (K_sub.mul y y) hlin
      have hL : K_sub.eq (K_sub.add (K_sub.mul y y)
                  (K_sub.add (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)) (K_sub.mul ε ε)))
                  (K_sub.mul (K_sub.add y ε) (K_sub.add y ε)) :=
        K_sub.eq_trans (K_sub.eq_symm (K_sub.add_assoc _ _ _)) (K_sub.eq_symm (K_sub.sq_add y ε))
      have hR : K_sub.eq (K_sub.add (K_sub.mul y y) δ) (K_sub.ofNat d) :=
        K_sub.eq_trans (K_sub.add_comm _ _) (K_sub.sub_add_cancel (K_sub.ofNat d) (K_sub.mul y y))
      exact K_sub.lt_congr hL hR h1
    -- 6. Pick rational q with y < q < y + eps.
    have hy_lt_yε : K_sub.lt y (K_sub.add y ε) :=
      K_sub.lt_congr (K_sub.add_zero y) (K_sub.eq_refl _) (K_sub.add_lt_add_left y hε)
    let ⟨q, hyq, hqyε⟩ := K_sub.dense_qrat y (K_sub.add y ε) hy_lt_yε
    have hq_pos_sub : K_sub.Pos (K_sub.ofQRat q) := K_sub.lt_trans hy_pos hyq
    have hq2_lt_d_sub : K_sub.lt (K_sub.ofQRat (QRat.mul q q)) (K_sub.ofNat d) :=
      K_sub.lt_congr (K_sub.eq_symm (K_sub.ofQRat_mul q q)) (K_sub.eq_refl _)
        (K_sub.lt_trans (K_sub.sq_lt_sq_of_nonneg (Or.inl hq_pos_sub) hqyε) hsq_lt)
    have hq2_lt_d_rat : QRat.lt (QRat.mul q q) (QRat.ofNat d) :=
      (K_sub.ofQRat_lt (QRat.mul q q) (QRat.ofNat d)).mpr hq2_lt_d_sub
    have hq2_lt_g2_full : K_full.lt (K_full.mul (K_full.ofQRat q) (K_full.ofQRat q))
                                    (K_full.mul g g) :=
      K_full.lt_congr (K_full.ofQRat_mul q q) (K_full.eq_symm hg_sq)
        ((K_full.ofQRat_lt (QRat.mul q q) (QRat.ofNat d)).mp hq2_lt_d_rat)
    have hq_lt_g_full : K_full.lt (K_full.ofQRat q) g :=
      K_full.lt_of_sq_lt_sq (Or.inl hg_pos) hq2_lt_g2_full
    have hq_le_y : K_sub.le (K_sub.ofQRat q) y :=
      K_sub.le_congr (hanchor q) (K_sub.eq_refl y) (hmono (K_full.ofQRat q) g hq_lt_g_full)
    exact K_sub.not_le_of_lt hyq hq_le_y
  | Or.inr (Or.inr hgt) =>
    -- Case d < y^2: let delta = y^2 - d > 0, denom = 2*y^2 + delta > 0, eps = (y*delta) / denom.
    let δ := K_sub.sub (K_sub.mul y y) (K_sub.ofNat d)
    have hδ : K_sub.Pos δ := (K_sub.lt_iff_pos_sub _ _).mp hgt
    let y2 := K_sub.mul y y
    have hy2 : K_sub.Pos y2 := K_sub.mul_pos hy_pos hy_pos
    let two_y2 := K_sub.mul (K_sub.ofNat 2) y2
    have h2y2 : K_sub.Pos two_y2 := K_sub.mul_pos (K_sub.ofNat_pos (nat_zero_lt_succ 1)) hy2
    let denom := K_sub.add two_y2 δ
    have hdenom : K_sub.Pos denom := K_sub.pos_add h2y2 hδ
    have hdenom_ne : ¬ K_sub.eq denom K_sub.zero := K_sub.pos_not_zero hdenom
    have hinv_pos : K_sub.Pos (K_sub.inv denom) := K_sub.inv_pos hdenom
    let ε := K_sub.mul (K_sub.mul y δ) (K_sub.inv denom)
    have hε : K_sub.Pos ε := K_sub.mul_pos (K_sub.mul_pos hy_pos hδ) hinv_pos
    -- 1. eps < y since delta < two_y2 + delta = denom.
    have hδ_lt_denom : K_sub.lt δ denom :=
      K_sub.lt_congr (K_sub.zero_add δ) (K_sub.eq_refl denom) (K_sub.add_lt_add_right δ h2y2)
    have hε_lt_y : K_sub.lt ε y := by
      have s1 := K_sub.mul_lt_mul_of_pos_right hinv_pos (K_sub.mul_lt_mul_of_pos_left hy_pos hδ_lt_denom)
      have s2 : K_sub.eq (K_sub.mul (K_sub.mul y denom) (K_sub.inv denom)) y :=
        K_sub.eq_trans (K_sub.mul_assoc y denom (K_sub.inv denom))
          (K_sub.eq_trans (K_sub.mul_congr (K_sub.eq_refl y) (K_sub.mul_inv_cancel hdenom_ne))
            (K_sub.mul_one y))
      exact K_sub.lt_congr (K_sub.eq_refl ε) s2 s1
    have hyε_pos : K_sub.Pos (K_sub.sub y ε) := (K_sub.lt_iff_pos_sub ε y).mp hε_lt_y
    -- 2. 2 * y * eps < delta since two_y2 < two_y2 + delta = denom.
    have h2y2_lt_denom : K_sub.lt two_y2 denom :=
      K_sub.lt_congr (K_sub.add_zero two_y2) (K_sub.eq_refl denom) (K_sub.add_lt_add_left two_y2 hδ)
    have h2yε_lt_δ : K_sub.lt (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)) δ := by
      have s1 := K_sub.mul_lt_mul_of_pos_right hinv_pos (K_sub.mul_lt_mul_of_pos_right hδ h2y2_lt_denom)
      have sL : K_sub.eq (K_sub.mul (K_sub.mul two_y2 δ) (K_sub.inv denom))
                         (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)) := by
        have t1 : K_sub.eq (K_sub.mul two_y2 δ) (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y (K_sub.mul y δ))) :=
          K_sub.eq_trans (K_sub.mul_assoc (K_sub.ofNat 2) y2 δ)
            (K_sub.mul_congr (K_sub.eq_refl _) (K_sub.mul_assoc y y δ))
        exact K_sub.eq_trans (K_sub.mul_congr t1 (K_sub.eq_refl _))
          (K_sub.eq_trans (K_sub.mul_assoc (K_sub.ofNat 2) _ _)
            (K_sub.mul_congr (K_sub.eq_refl _) (K_sub.mul_assoc y (K_sub.mul y δ) (K_sub.inv denom))))
      have sR : K_sub.eq (K_sub.mul (K_sub.mul denom δ) (K_sub.inv denom)) δ :=
        K_sub.eq_trans (K_sub.mul_right_comm denom δ (K_sub.inv denom))
          (K_sub.eq_trans (K_sub.mul_congr (K_sub.mul_inv_cancel hdenom_ne) (K_sub.eq_refl δ))
            (K_sub.one_mul δ))
      exact K_sub.lt_congr sL sR s1
    -- 3. d = y^2 - delta < y^2 - 2*y*eps < (y - eps)^2.
    have hd_lt_sq : K_sub.lt (K_sub.ofNat d) (K_sub.mul (K_sub.sub y ε) (K_sub.sub y ε)) := by
      have hneg := (K_sub.neg_lt_neg_iff _ _).mpr h2yε_lt_δ
      have h1 : K_sub.lt (K_sub.sub y2 δ) (K_sub.sub y2 (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε))) :=
        K_sub.add_lt_add_left y2 hneg
      have hd_eq : K_sub.eq (K_sub.sub y2 δ) (K_sub.ofNat d) :=
        K_sub.eq_trans (K_sub.add_congr (K_sub.eq_refl y2) (K_sub.neg_sub y2 (K_sub.ofNat d)))
          (K_sub.eq_trans (K_sub.eq_symm (K_sub.add_assoc y2 (K_sub.ofNat d) (K_sub.neg y2)))
            (K_sub.eq_trans (K_sub.add_congr (K_sub.add_comm y2 (K_sub.ofNat d)) (K_sub.eq_refl _))
              (K_sub.add_sub_cancel (K_sub.ofNat d) y2)))
      have h2 : K_sub.lt (K_sub.sub y2 (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε)))
                         (K_sub.add (K_sub.sub y2 (K_sub.mul (K_sub.ofNat 2) (K_sub.mul y ε))) (K_sub.mul ε ε)) :=
        K_sub.lt_congr (K_sub.add_zero _) (K_sub.eq_refl _)
          (K_sub.add_lt_add_left _ (K_sub.mul_pos hε hε))
      exact K_sub.lt_congr hd_eq (K_sub.eq_symm (sq_sub_eq K_sub y ε)) (K_sub.lt_trans h1 h2)
    -- 4. Pick rational q with y - eps < q < y.
    have hyε_lt_y : K_sub.lt (K_sub.sub y ε) y :=
      (K_sub.lt_iff_pos_sub (K_sub.sub y ε) y).mpr
        (K_sub.pos_congr
          (K_sub.eq_symm (K_sub.eq_trans (K_sub.add_congr (K_sub.eq_refl y) (K_sub.neg_sub y ε))
            (K_sub.eq_trans (K_sub.eq_symm (K_sub.add_assoc y ε (K_sub.neg y)))
              (K_sub.eq_trans (K_sub.add_congr (K_sub.add_comm y ε) (K_sub.eq_refl _))
                (K_sub.add_sub_cancel ε y)))))
          hε)
    let ⟨q, hyεq, hqy⟩ := K_sub.dense_qrat (K_sub.sub y ε) y hyε_lt_y
    have hq_pos_sub : K_sub.Pos (K_sub.ofQRat q) := K_sub.lt_trans hyε_pos hyεq
    have hq_pos_full : K_full.Pos (K_full.ofQRat q) :=
      (K_full.ofQRat_pos_iff q).mpr ((K_sub.ofQRat_pos_iff q).mp hq_pos_sub)
    have hd_lt_q2_sub : K_sub.lt (K_sub.ofNat d) (K_sub.ofQRat (QRat.mul q q)) :=
      K_sub.lt_congr (K_sub.eq_refl _) (K_sub.eq_symm (K_sub.ofQRat_mul q q))
        (K_sub.lt_trans hd_lt_sq (K_sub.sq_lt_sq_of_nonneg (Or.inl hyε_pos) hyεq))
    have hd_lt_q2_rat : QRat.lt (QRat.ofNat d) (QRat.mul q q) :=
      (K_sub.ofQRat_lt (QRat.ofNat d) (QRat.mul q q)).mpr hd_lt_q2_sub
    have hg2_lt_q2_full : K_full.lt (K_full.mul g g)
                                    (K_full.mul (K_full.ofQRat q) (K_full.ofQRat q)) :=
      K_full.lt_congr (K_full.eq_symm hg_sq) (K_full.ofQRat_mul q q)
        ((K_full.ofQRat_lt (QRat.ofNat d) (QRat.mul q q)).mp hd_lt_q2_rat)
    have hg_lt_q_full : K_full.lt g (K_full.ofQRat q) :=
      K_full.lt_of_sq_lt_sq (Or.inl hq_pos_full) hg2_lt_q2_full
    have hy_le_q : K_sub.le y (K_sub.ofQRat q) :=
      K_sub.le_congr (K_sub.eq_refl y) (hanchor q) (hmono g (K_full.ofQRat q) hg_lt_q_full)
    exact K_sub.not_le_of_lt hqy hy_le_q

/-! ## Section 3: Universal k-generator tower non-collapsibility and countability -/

/-- Universal 2^k to 2^(k-1) order-retraction obstruction on the top generator. -/
theorem multiQuad_no_order_retraction_step {d : Nat} {ds : List Nat}
    (hind : IndepList QRatField (d :: ds)) :
    ¬ ∃ r : (MultiQuad (d :: ds) hind).K → (MultiQuad ds (indepList_tail hind)).K,
        (∀ x y, (MultiQuad (d :: ds) hind).lt x y →
          (MultiQuad ds (indepList_tail hind)).le (r x) (r y)) ∧
        (∀ q, (MultiQuad ds (indepList_tail hind)).eq (r (embStep QRatField hind q)) q) :=
  let prev := buildTower QRatField ds (indepList_tail hind)
  qext_no_order_retraction prev.field (prev.liftsNoSqrt d hind)

/-- Universal arbitrary-drop obstruction: dropping ANY generator d_i from ds leaves a
    2^(k-1)-dimensional subfield onto which MultiQuad ds admits NO monotone Q-anchored map. -/
theorem multiQuad_no_qrat_anchored_collapse_dropAny {ds : List Nat} {d' : Nat}
    (hind : IndepList QRatField ds) (idx : ListIdx ds d') :
    ¬ ∃ r : (MultiQuad ds hind).K → (MultiQuad (removeIdx ds idx) (indepList_remove hind idx)).K,
        (∀ x y, (MultiQuad ds hind).lt x y →
          (MultiQuad (removeIdx ds idx) (indepList_remove hind idx)).le (r x) (r y)) ∧
        (∀ q : QRat,
          (MultiQuad (removeIdx ds idx) (indepList_remove hind idx)).eq
            (r ((MultiQuad ds hind).ofQRat q))
            ((MultiQuad (removeIdx ds idx) (indepList_remove hind idx)).ofQRat q)) :=
  no_qrat_anchored_monotone_of_missing_sqrt
    (MultiQuad ds hind)
    (MultiQuad (removeIdx ds idx) (indepList_remove hind idx))
    (genOfIdx QRatField hind idx)
    (genOfIdx_pos QRatField hind idx)
    (genOfIdx_sq QRatField hind idx)
    (noFieldSqrt_removeIdx QRatField hind idx)

/-- Universal 2^k to 1 collapse obstruction onto QRat for every non-empty tower. -/
theorem multiQuad_no_order_retraction_to_QRat {d : Nat} {ds : List Nat}
    (hind : IndepList QRatField (d :: ds)) :
    ¬ ∃ r : (MultiQuad (d :: ds) hind).K → QRat,
        (∀ x y, (MultiQuad (d :: ds) hind).lt x y → QRatField.le (r x) (r y)) ∧
        (∀ q : QRat, QRat.eq (r ((MultiQuad (d :: ds) hind).ofQRat q)) q) :=
  no_qrat_anchored_monotone_of_missing_sqrt
    (MultiQuad (d :: ds) hind)
    QRatField
    (genOfIdx QRatField hind ListIdx.here)
    (genOfIdx_pos QRatField hind ListIdx.here)
    (genOfIdx_sq QRatField hind ListIdx.here)
    (indepList_head hind)

/-- Universal cross-field incomparability: if generator d' of ds1 is independent of ds2,
    there is NO monotone Q-anchored map from MultiQuad ds1 to MultiQuad ds2. -/
theorem multiQuad_no_cross_monotone {ds1 ds2 : List Nat} {d' : Nat}
    (h1 : IndepList QRatField ds1) (h2 : IndepList QRatField ds2)
    (idx : ListIdx ds1 d') (hcross : IndepList QRatField (d' :: ds2)) :
    ¬ ∃ r : (MultiQuad ds1 h1).K → (MultiQuad ds2 h2).K,
        (∀ x y, (MultiQuad ds1 h1).lt x y → (MultiQuad ds2 h2).le (r x) (r y)) ∧
        (∀ q : QRat, (MultiQuad ds2 h2).eq
          (r ((MultiQuad ds1 h1).ofQRat q)) ((MultiQuad ds2 h2).ofQRat q)) :=
  no_qrat_anchored_monotone_of_missing_sqrt
    (MultiQuad ds1 h1)
    (MultiQuad ds2 h2)
    (genOfIdx QRatField h1 idx)
    (genOfIdx_pos QRatField h1 idx)
    (genOfIdx_sq QRatField h1 idx)
    (noFieldSqrt_multiQuad h2 hcross)

/-- Constructive Cantor countability at EVERY tower depth k:
    MultiQuad ds always injects into QRat as a bare set (cardinality never prevents collapse). -/
theorem multiQuad_countable_injection_into_QRat {ds : List Nat}
    (hind : IndepList QRatField ds) :
    ∃ f : (MultiQuad ds hind).K → QRat,
      ∀ x y : (MultiQuad ds hind).K, QRat.eq (f x) (f y) → x = y := by
  refine ⟨fun x => QRat.ofNat ((MultiQuad ds hind).encode x), ?_⟩
  intro x y heq
  have hn : (MultiQuad ds hind).encode x = (MultiQuad ds hind).encode y :=
    (QRat.ofNat_eq_iff _ _).mp heq
  exact (MultiQuad ds hind).encode_inj hn

/-! ## Section 4: Zero-axiom, zero-NatOps prime descent (M = 2, 3, 5) -/

theorem nat_mul_cancel_left {M : Nat} (hM : NatLt 0 M) :
    ∀ {a b : Nat}, M * a = M * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have h0 : M * b + M = 0 := h.symm
    have hM0 : M = 0 := nat_eq_zero_of_add_eq_zero_right h0
    rw [hM0] at hM
    exact False.elim (natLt_irrefl 0 hM)
  | a + 1, 0, h => by
    have h0 : M * a + M = 0 := h
    have hM0 : M = 0 := nat_eq_zero_of_add_eq_zero_right h0
    rw [hM0] at hM
    exact False.elim (natLt_irrefl 0 hM)
  | a + 1, b + 1, h =>
    congrArg Nat.succ (nat_mul_cancel_left hM (nat_add_right_cancel h))

theorem nat_mul_ne_mul_add {M r : Nat} (hr0 : NatLt 0 r) (hrM : NatLt r M) :
    ∀ a b : Nat, M * a ≠ M * b + r
  | 0, 0, h => by
    have hr : r = 0 := Eq.trans (nat_zero_add r).symm h.symm
    rw [hr] at hr0
    exact natLt_irrefl 0 hr0
  | 0, b + 1, h => by
    have hr : r = 0 := nat_eq_zero_of_add_eq_zero_right h.symm
    rw [hr] at hr0
    exact natLt_irrefl 0 hr0
  | a + 1, 0, h => by
    have h1 : M * a + M = r := Eq.trans h (nat_zero_add r)
    have hle : NatLt (M * a + M) M := by rw [h1]; exact hrM
    have hM_le : NatLt M (M + 1) := ⟨0, rfl⟩
    -- M <= M*a + M < M contradicts irreflexivity
    match hle with
    | ⟨k, hk⟩ =>
      have heq : M + (M * a + (k + 1)) = M + 0 := by
        rw [nat_add_zero, nat_add_left_comm, ← nat_add_assoc]
        exact hk
      have hz : M * a + (k + 1) = 0 := nat_add_left_cancel heq
      exact nat_succ_ne_zero k (nat_eq_zero_of_add_eq_zero_right hz)
  | a + 1, b + 1, h => by
    have h1 : M * a + M = (M * b + r) + M :=
      Eq.trans h (nat_add_right_comm (M * b) M r)
    exact nat_mul_ne_mul_add hr0 hrM a b (nat_add_right_cancel h1)

theorem natLt_of_lt_of_lt_succ {a b c : Nat} (h1 : NatLt a b) (h2 : NatLt b (c + 1)) :
    NatLt a c := by
  match h1, h2 with
  | ⟨k1, hk1⟩, ⟨k2, hk2⟩ =>
    refine ⟨k1 + k2, ?_⟩
    have hsum : (a + (k1 + k2)) + 1 + 1 = c + 1 := by
      rw [← hk2, ← hk1]
      rw [nat_add_assoc a (k1 + 1) (k2 + 1), nat_add_assoc k1 1 (k2 + 1),
          nat_add_left_comm 1 k2 1, ← nat_add_assoc k1 k2 (1 + 1),
          ← nat_add_assoc a (k1 + k2) (1 + 1), ← nat_add_assoc (a + (k1 + k2)) 1 1]
    exact nat_succ_inj hsum

theorem noRatSqrt_of_prime_descent {M m : Nat} (hM : NatLt 1 M)
    (hsq : ∀ a t : Nat, a * a = M * t → ∃ a', a = M * a')
    (hmul : ∀ b t : Nat, m * (b * b) = M * t → ∃ b', b = M * b') :
    NoRatSqrt (M * m) := by
  have hM0 : NatLt 0 M := natLt_trans (nat_zero_lt_succ 0) hM
  have hbound : ∀ bound : Nat, ∀ a b : Nat, NatLt b bound → NatLt 0 b →
      a * a ≠ (M * m) * (b * b) := by
    intro bound
    induction bound with
    | zero =>
      intro a b hb _
      match hb with
      | ⟨k, hk⟩ => exact False.elim (nat_succ_ne_zero (b + k) hk)
    | succ bound' ih =>
      intro a b hb hb0 heq
      have h1 : a * a = M * (m * (b * b)) := Eq.trans heq (nat_mul_assoc M m (b * b))
      let ⟨a', ha'⟩ := hsq a (m * (b * b)) h1
      have h2 : M * (M * (a' * a')) = M * (m * (b * b)) := by
        have s1 : (M * a') * (M * a') = M * (M * (a' * a')) := by
          rw [nat_mul_assoc M a' (M * a'), nat_mul_left_comm a' M a', ← nat_mul_assoc M a' a']
        exact Eq.trans (Eq.trans s1.symm (by rw [← ha'])) h1
      have h3 : m * (b * b) = M * (a' * a') := (nat_mul_cancel_left hM0 h2).symm
      let ⟨b', hb'⟩ := hmul b (a' * a') h3
      have h4 : M * ((M * m) * (b' * b')) = M * (a' * a') := by
        have s1 : m * ((M * b') * (M * b')) = M * ((M * m) * (b' * b')) := by
          have t1 : (M * b') * (M * b') = M * (M * (b' * b')) := by
            rw [nat_mul_assoc M b' (M * b'), nat_mul_left_comm b' M b', ← nat_mul_assoc M b' b']
          rw [t1, nat_mul_left_comm m M (M * (b' * b')), nat_mul_left_comm m M (b' * b'),
              nat_mul_assoc M m (b' * b')]
        exact Eq.trans (Eq.trans s1.symm (by rw [← hb'])) h3
      have h5 : a' * a' = (M * m) * (b' * b') := (nat_mul_cancel_left hM0 h4).symm
      have hb'0 : NatLt 0 b' := by
        match b' with
        | 0 =>
          have hbzero : b = 0 := Eq.trans hb' (nat_mul_zero M)
          rw [hbzero] at hb0
          exact False.elim (natLt_irrefl 0 hb0)
        | k + 1 => exact nat_zero_lt_succ k
      have hb'_lt_b : NatLt b' b := by
        match hM, hb'0 with
        | ⟨kM, hkM⟩, ⟨kb, hkb⟩ =>
          have hMeq : M = kM + 2 := by
            rw [← hkM, nat_succ_add, nat_zero_add, nat_add_comm]
          have hbeq : b' = kb + 1 := by
            rw [← hkb, nat_zero_add]
          refine ⟨kM * b' + kb, ?_⟩
          rw [hb', hMeq]
          have s1 : (kM + 2) * b' = kM * b' + (b' + b') := by
            rw [nat_add_mul, nat_succ_mul 1 b', nat_one_mul b']
          rw [s1, nat_add_assoc (kM * b') kb 1, ← hbeq, nat_add_left_comm b' (kM * b') b']
      exact ih a' b' (natLt_of_lt_of_lt_succ hb'_lt_b hb) hb'0 h5
  intro p q hq
  exact hbound (q + 1) p q ⟨0, rfl⟩ hq

/-! ### 2-adic descent (proves 2, 6, 10, 30, 990, ...) -/

theorem nat_mod2 : ∀ n : Nat, (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_mod2 n with
    | Or.inl ⟨k, hk⟩ => Or.inr ⟨k, congrArg Nat.succ hk⟩
    | Or.inr ⟨k, hk⟩ => Or.inl ⟨k + 1, by rw [hk]; rfl⟩

theorem nat_two_dvd_of_sq (a t : Nat) (h : a * a = 2 * t) : ∃ a', a = 2 * a' := by
  match nat_mod2 a with
  | Or.inl hk => exact hk
  | Or.inr ⟨k, hk⟩ =>
    have hsq : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := by
      rw [nat_add_mul, nat_mul_add, nat_mul_one, nat_one_mul]
      rw [nat_mul_assoc 2 k (2 * k), nat_mul_left_comm k 2 k]
      rw [nat_add_assoc, ← nat_add_assoc (2 * k) (2 * k) 1]
      rw [← nat_add_assoc (2 * (2 * (k * k))) (2 * k + 2 * k) 1]
      rw [nat_mul_add 2 (2 * (k * k)) (2 * k), nat_succ_mul 1 (2 * k), nat_one_mul (2 * k)]
    rw [hk, hsq] at h
    exact False.elim (nat_mul_ne_mul_add (M := 2) (r := 1)
      (nat_zero_lt_succ 0) ⟨0, rfl⟩ t (2 * (k * k) + 2 * k) h.symm)

theorem noRatSqrt_two_mul_odd (k : Nat) : NoRatSqrt (2 * (2 * k + 1)) := by
  refine noRatSqrt_of_prime_descent (M := 2) (m := 2 * k + 1) ⟨0, rfl⟩ nat_two_dvd_of_sq ?_
  intro b t h
  match nat_mod2 b with
  | Or.inl hu => exact hu
  | Or.inr ⟨u, hu⟩ =>
    have hbb : b * b = 2 * (2 * (u * u) + 2 * u) + 1 := by
      rw [hu, nat_add_mul, nat_mul_add, nat_mul_one, nat_one_mul]
      rw [nat_mul_assoc 2 u (2 * u), nat_mul_left_comm u 2 u]
      rw [nat_add_assoc, ← nat_add_assoc (2 * u) (2 * u) 1]
      rw [← nat_add_assoc (2 * (2 * (u * u))) (2 * u + 2 * u) 1]
      rw [nat_mul_add 2 (2 * (u * u)) (2 * u), nat_succ_mul 1 (2 * u), nat_one_mul (2 * u)]
    let s := 2 * (u * u) + 2 * u
    have hlhs : (2 * k + 1) * (2 * s + 1) = 2 * (k * (2 * s + 1) + s) + 1 := by
      rw [nat_add_mul, nat_one_mul, nat_mul_assoc 2 k (2 * s + 1), ← nat_add_assoc,
          ← nat_mul_add 2 (k * (2 * s + 1)) s]
    have hbad : 2 * t = 2 * (k * (2 * s + 1) + s) + 1 :=
      Eq.trans h.symm (Eq.trans (congrArg (fun x => (2 * k + 1) * x) hbb) hlhs)
    exact False.elim (nat_mul_ne_mul_add (M := 2) (r := 1) (nat_zero_lt_succ 0) ⟨0, rfl⟩
      t (k * (2 * s + 1) + s) hbad)

/-! ### 3-adic descent (proves 3, 15, 33, ...) -/

theorem nat_mod3 : ∀ n : Nat, (∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 1) ∨ (∃ k, n = 3 * k + 2)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_mod3 n with
    | Or.inl ⟨k, hk⟩ => Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)
    | Or.inr (Or.inl ⟨k, hk⟩) => Or.inr (Or.inr ⟨k, congrArg Nat.succ hk⟩)
    | Or.inr (Or.inr ⟨k, hk⟩) => Or.inl ⟨k + 1, by rw [hk]; rfl⟩

theorem nat_sq_mod3_non0 {a : Nat}
    (h : (∃ k, a = 3 * k + 1) ∨ (∃ k, a = 3 * k + 2)) :
    ∃ s, a * a = 3 * s + 1 := by
  match h with
  | Or.inl ⟨k, hk⟩ =>
    refine ⟨3 * (k * k) + 2 * k, ?_⟩
    rw [hk, nat_add_mul, nat_mul_add, nat_mul_one, nat_one_mul]
    rw [nat_mul_assoc 3 k (3 * k), nat_mul_left_comm k 3 k]
    rw [nat_add_assoc, ← nat_add_assoc (3 * k) (3 * k) 1]
    rw [← nat_add_assoc (3 * (3 * (k * k))) (3 * k + 3 * k) 1]
    rw [nat_mul_add 3 (3 * (k * k)) (2 * k), nat_mul_left_comm 3 2 k,
        nat_succ_mul 1 (3 * k), nat_one_mul (3 * k)]
  | Or.inr ⟨k, hk⟩ =>
    refine ⟨3 * (k * k) + 4 * k + 1, ?_⟩
    rw [hk, nat_add_mul, nat_mul_add, nat_mul_add]
    rw [nat_mul_assoc 3 k (3 * k), nat_mul_left_comm k 3 k]
    have h2 : (3 * k) * 2 + 2 * (3 * k) = 3 * (4 * k) := by
      rw [nat_mul_comm (3 * k) 2, nat_mul_left_comm 2 3 k, ← nat_mul_add 3 (2 * k) (2 * k)]
      rw [← nat_add_mul 2 2 k]
    rw [nat_add_assoc, ← nat_add_assoc ((3 * k) * 2) (2 * (3 * k)) (2 * 2), h2]
    rw [nat_mul_add 3 (3 * (k * k) + 4 * k) 1, nat_mul_add 3 (3 * (k * k)) (4 * k), nat_mul_one]
    rw [nat_add_assoc, nat_add_assoc]

theorem nat_three_dvd_of_sq (a t : Nat) (h : a * a = 3 * t) : ∃ a', a = 3 * a' := by
  match nat_mod3 a with
  | Or.inl hk => exact hk
  | Or.inr hnon0 =>
    let ⟨s, hs⟩ := nat_sq_mod3_non0 hnon0
    exact False.elim (nat_mul_ne_mul_add (M := 3) (r := 1)
      (nat_zero_lt_succ 0) ⟨1, rfl⟩ t s (Eq.trans h.symm hs))

theorem noRatSqrt_three_mul_non3 {k r : Nat} (hr0 : NatLt 0 r) (hr3 : NatLt r 3) :
    NoRatSqrt (3 * (3 * k + r)) := by
  refine noRatSqrt_of_prime_descent (M := 3) (m := 3 * k + r) ⟨1, rfl⟩ nat_three_dvd_of_sq ?_
  intro b t h
  match nat_mod3 b with
  | Or.inl hu => exact hu
  | Or.inr hnon0 =>
    let ⟨s, hs⟩ := nat_sq_mod3_non0 hnon0
    have hlhs : (3 * k + r) * (3 * s + 1) = 3 * (k * (3 * s + 1) + r * s) + r := by
      rw [nat_add_mul, nat_mul_add r (3 * s) 1, nat_mul_one r,
          nat_mul_assoc 3 k (3 * s + 1), nat_mul_left_comm r 3 s,
          ← nat_add_assoc, ← nat_mul_add 3 (k * (3 * s + 1)) (r * s)]
    have hbad : 3 * t = 3 * (k * (3 * s + 1) + r * s) + r :=
      Eq.trans h.symm (Eq.trans (congrArg (fun x => (3 * k + r) * x) hs) hlhs)
    exact False.elim (nat_mul_ne_mul_add (M := 3) (r := r) hr0 hr3 t (k * (3 * s + 1) + r * s) hbad)

/-! ### 5-adic descent (proves 5, ...) -/

theorem nat_mod5 : ∀ n : Nat,
    (∃ k, n = 5 * k) ∨ (∃ k, n = 5 * k + 1) ∨ (∃ k, n = 5 * k + 2)
    ∨ (∃ k, n = 5 * k + 3) ∨ (∃ k, n = 5 * k + 4)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_mod5 n with
    | Or.inl ⟨k, hk⟩ => Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)
    | Or.inr (Or.inl ⟨k, hk⟩) => Or.inr (Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩))
    | Or.inr (Or.inr (Or.inl ⟨k, hk⟩)) => Or.inr (Or.inr (Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)))
    | Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk⟩))) => Or.inr (Or.inr (Or.inr (Or.inr ⟨k, congrArg Nat.succ hk⟩)))
    | Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk⟩))) => Or.inl ⟨k + 1, by rw [hk]; rfl⟩

theorem nat_sq_mod5_non0 {a : Nat}
    (h : (∃ k, a = 5 * k + 1) ∨ (∃ k, a = 5 * k + 2)
       ∨ (∃ k, a = 5 * k + 3) ∨ (∃ k, a = 5 * k + 4)) :
    (∃ s, a * a = 5 * s + 1) ∨ (∃ s, a * a = 5 * s + 4) := by
  have expand : ∀ (k r : Nat), (5 * k + r) * (5 * k + r) = 5 * (5 * (k * k) + 2 * (r * k)) + r * r := by
    intro k r
    rw [nat_add_mul, nat_mul_add, nat_mul_add]
    rw [nat_mul_assoc 5 k (5 * k), nat_mul_left_comm k 5 k]
    have hmid : (5 * k) * r + r * (5 * k) = 5 * (2 * (r * k)) := by
      rw [nat_mul_comm (5 * k) r, nat_mul_left_comm r 5 k, ← nat_mul_add 5 (r * k) (r * k)]
      rw [nat_succ_mul 1 (r * k), nat_one_mul (r * k)]
    rw [nat_add_assoc, ← nat_add_assoc ((5 * k) * r) (r * (5 * k)) (r * r), hmid]
    rw [← nat_add_assoc, ← nat_mul_add 5 (5 * (k * k)) (2 * (r * k))]
  match h with
  | Or.inl ⟨k, hk⟩ =>
    exact Or.inl ⟨5 * (k * k) + 2 * (1 * k), by rw [hk]; exact expand k 1⟩
  | Or.inr (Or.inl ⟨k, hk⟩) =>
    exact Or.inr ⟨5 * (k * k) + 2 * (2 * k), by rw [hk]; exact expand k 2⟩
  | Or.inr (Or.inr (Or.inl ⟨k, hk⟩)) =>
    refine Or.inr ⟨(5 * (k * k) + 2 * (3 * k)) + 1, ?_⟩
    rw [hk, expand k 3, nat_mul_add 5 _ 1, nat_mul_one 5, nat_add_assoc]
  | Or.inr (Or.inr (Or.inr ⟨k, hk⟩)) =>
    refine Or.inl ⟨(5 * (k * k) + 2 * (4 * k)) + 3, ?_⟩
    rw [hk, expand k 4, nat_mul_add 5 _ 3, nat_add_assoc]

theorem nat_five_dvd_of_sq (a t : Nat) (h : a * a = 5 * t) : ∃ a', a = 5 * a' := by
  match nat_mod5 a with
  | Or.inl hk => exact hk
  | Or.inr hnon0 =>
    match nat_sq_mod5_non0 hnon0 with
    | Or.inl ⟨s, hs⟩ =>
      exact False.elim (nat_mul_ne_mul_add (M := 5) (r := 1)
        (nat_zero_lt_succ 0) ⟨3, rfl⟩ t s (Eq.trans h.symm hs))
    | Or.inr ⟨s, hs⟩ =>
      exact False.elim (nat_mul_ne_mul_add (M := 5) (r := 4)
        (nat_zero_lt_succ 3) ⟨0, rfl⟩ t s (Eq.trans h.symm hs))

theorem noRatSqrt_5 : NoRatSqrt 5 := by
  have h5 : 5 = 5 * 1 := rfl
  rw [h5]
  refine noRatSqrt_of_prime_descent (M := 5) (m := 1) ⟨3, rfl⟩ nat_five_dvd_of_sq ?_
  intro b t h
  exact nat_five_dvd_of_sq b t (Eq.trans (nat_one_mul (b * b)).symm h)

/-! ### Certified generator independence witnesses -/

theorem noRatSqrt_2 : QRatField.NoFieldSqrt 2 := noRatSqrt_qrat (noRatSqrt_two_mul_odd 0)
theorem noRatSqrt_3 : QRatField.NoFieldSqrt 3 := noRatSqrt_qrat (noRatSqrt_three_mul_non3 (k := 0) (r := 1) (nat_zero_lt_succ 0) ⟨1, rfl⟩)
theorem noRatSqrt_5_qrat : QRatField.NoFieldSqrt 5 := noRatSqrt_qrat noRatSqrt_5
theorem noRatSqrt_6 : QRatField.NoFieldSqrt 6 := noRatSqrt_qrat (noRatSqrt_two_mul_odd 1)
theorem noRatSqrt_10 : QRatField.NoFieldSqrt 10 := noRatSqrt_qrat (noRatSqrt_two_mul_odd 2)
theorem noRatSqrt_15 : QRatField.NoFieldSqrt 15 := noRatSqrt_qrat (noRatSqrt_three_mul_non3 (k := 1) (r := 2) (nat_zero_lt_succ 1) ⟨0, rfl⟩)
theorem noRatSqrt_30 : QRatField.NoFieldSqrt 30 := noRatSqrt_qrat (noRatSqrt_two_mul_odd 7)
theorem noRatSqrt_33 : QRatField.NoFieldSqrt 33 := noRatSqrt_qrat (noRatSqrt_three_mul_non3 (k := 3) (r := 2) (nat_zero_lt_succ 1) ⟨0, rfl⟩)
theorem noRatSqrt_990 : QRatField.NoFieldSqrt 990 := noRatSqrt_qrat (noRatSqrt_two_mul_odd 247)

theorem indepList_2 : IndepList QRatField [2] := by
  intro p hp
  cases hp with
  | head => exact noRatSqrt_2
  | skip _ h => cases h
  | cons _ h => cases h

theorem indepList_30 : IndepList QRatField [30] := by
  intro p hp
  cases hp with
  | head => exact noRatSqrt_30
  | skip _ h => cases h
  | cons _ h => cases h

theorem indepList_33 : IndepList QRatField [33] := by
  intro p hp
  cases hp with
  | head => exact noRatSqrt_33
  | skip _ h => cases h
  | cons _ h => cases h

theorem indepList_2_3 : IndepList QRatField [2, 3] := by
  intro p hp
  cases hp with
  | head => exact noRatSqrt_2
  | skip _ h1 =>
    cases h1 with
    | head => exact noRatSqrt_3
    | skip _ h2 => cases h2
    | cons _ h2 => cases h2
  | cons _ h1 =>
    cases h1 with
    | head => exact noRatSqrt_6
    | skip _ h2 => cases h2
    | cons _ h2 => cases h2

theorem indepList_30_33 : IndepList QRatField [30, 33] := by
  intro p hp
  cases hp with
  | head => exact noRatSqrt_30
  | skip _ h1 =>
    cases h1 with
    | head => exact noRatSqrt_33
    | skip _ h2 => cases h2
    | cons _ h2 => cases h2
  | cons _ h1 =>
    cases h1 with
    | head => exact noRatSqrt_990
    | skip _ h2 => cases h2
    | cons _ h2 => cases h2

theorem indepList_33_30 : IndepList QRatField [33, 30] :=
  indepList_swap indepList_30_33

theorem indepList_2_3_5 : IndepList QRatField [2, 3, 5] := by
  intro p hp
  cases hp with
  | head => exact noRatSqrt_2
  | skip _ h1 =>
    cases h1 with
    | head => exact noRatSqrt_3
    | skip _ h2 =>
      cases h2 with
      | head => exact noRatSqrt_5_qrat
      | skip _ h3 => cases h3
      | cons _ h3 => cases h3
    | cons _ h2 =>
      cases h2 with
      | head => exact noRatSqrt_15
      | skip _ h3 => cases h3
      | cons _ h3 => cases h3
  | cons _ h1 =>
    cases h1 with
    | head => exact noRatSqrt_6
    | skip _ h2 =>
      cases h2 with
      | head => exact noRatSqrt_10
      | skip _ h3 => cases h3
      | cons _ h3 => cases h3
    | cons _ h2 =>
      cases h2 with
      | head => exact noRatSqrt_30
      | skip _ h3 => cases h3
      | cons _ h3 => cases h3

/-! ### Concrete headline instantiations: Wave-Trap (30, 33) and 8D Q(sqrt 2, sqrt 3, sqrt 5) -/

/-- Live Wave-Trap (30, 33) 4D ordered field instantiated from the universal tower. -/
def Q_30_33 : OrderedSetoidField := MultiQuad [30, 33] indepList_30_33

/-- 8-dimensional ordered field Q(sqrt 2, sqrt 3, sqrt 5) instantiated from the universal tower. -/
def Q_2_3_5 : OrderedSetoidField := MultiQuad [2, 3, 5] indepList_2_3_5

theorem no_cross_Q30_to_Q33 :
    ¬ ∃ r : (MultiQuad [30] indepList_30).K → (MultiQuad [33] indepList_33).K,
        (∀ x y, (MultiQuad [30] indepList_30).lt x y → (MultiQuad [33] indepList_33).le (r x) (r y)) ∧
        (∀ q : QRat, (MultiQuad [33] indepList_33).eq
          (r ((MultiQuad [30] indepList_30).ofQRat q)) ((MultiQuad [33] indepList_33).ofQRat q)) :=
  multiQuad_no_cross_monotone indepList_30 indepList_33 ListIdx.here indepList_30_33

theorem no_cross_Q33_to_Q30 :
    ¬ ∃ r : (MultiQuad [33] indepList_33).K → (MultiQuad [30] indepList_30).K,
        (∀ x y, (MultiQuad [33] indepList_33).lt x y → (MultiQuad [30] indepList_30).le (r x) (r y)) ∧
        (∀ q : QRat, (MultiQuad [30] indepList_30).eq
          (r ((MultiQuad [33] indepList_33).ofQRat q)) ((MultiQuad [30] indepList_30).ofQRat q)) :=
  multiQuad_no_cross_monotone indepList_33 indepList_30 ListIdx.here indepList_33_30

theorem no_collapse_8D_to_4D_drop2 :
    ¬ ∃ r : Q_2_3_5.K → (MultiQuad (removeIdx [2, 3, 5] ListIdx.here)
              (indepList_remove indepList_2_3_5 ListIdx.here)).K,
        (∀ x y, Q_2_3_5.lt x y →
          (MultiQuad (removeIdx [2, 3, 5] ListIdx.here)
            (indepList_remove indepList_2_3_5 ListIdx.here)).le (r x) (r y)) ∧
        (∀ q : QRat,
          (MultiQuad (removeIdx [2, 3, 5] ListIdx.here)
            (indepList_remove indepList_2_3_5 ListIdx.here)).eq
            (r (Q_2_3_5.ofQRat q))
            ((MultiQuad (removeIdx [2, 3, 5] ListIdx.here)
              (indepList_remove indepList_2_3_5 ListIdx.here)).ofQRat q)) :=
  multiQuad_no_qrat_anchored_collapse_dropAny indepList_2_3_5 ListIdx.here

theorem no_collapse_8D_to_4D_drop3 :
    ¬ ∃ r : Q_2_3_5.K → (MultiQuad (removeIdx [2, 3, 5] (ListIdx.there ListIdx.here))
              (indepList_remove indepList_2_3_5 (ListIdx.there ListIdx.here))).K,
        (∀ x y, Q_2_3_5.lt x y →
          (MultiQuad (removeIdx [2, 3, 5] (ListIdx.there ListIdx.here))
            (indepList_remove indepList_2_3_5 (ListIdx.there ListIdx.here))).le (r x) (r y)) ∧
        (∀ q : QRat,
          (MultiQuad (removeIdx [2, 3, 5] (ListIdx.there ListIdx.here))
            (indepList_remove indepList_2_3_5 (ListIdx.there ListIdx.here))).eq
            (r (Q_2_3_5.ofQRat q))
            ((MultiQuad (removeIdx [2, 3, 5] (ListIdx.there ListIdx.here))
              (indepList_remove indepList_2_3_5 (ListIdx.there ListIdx.here))).ofQRat q)) :=
  multiQuad_no_qrat_anchored_collapse_dropAny indepList_2_3_5 (ListIdx.there ListIdx.here)

theorem no_collapse_8D_to_4D_drop5 :
    ¬ ∃ r : Q_2_3_5.K → (MultiQuad (removeIdx [2, 3, 5] (ListIdx.there (ListIdx.there ListIdx.here)))
              (indepList_remove indepList_2_3_5 (ListIdx.there (ListIdx.there ListIdx.here)))).K,
        (∀ x y, Q_2_3_5.lt x y →
          (MultiQuad (removeIdx [2, 3, 5] (ListIdx.there (ListIdx.there ListIdx.here)))
            (indepList_remove indepList_2_3_5 (ListIdx.there (ListIdx.there ListIdx.here)))).le (r x) (r y)) ∧
        (∀ q : QRat,
          (MultiQuad (removeIdx [2, 3, 5] (ListIdx.there (ListIdx.there ListIdx.here)))
            (indepList_remove indepList_2_3_5 (ListIdx.there (ListIdx.there ListIdx.here)))).eq
            (r (Q_2_3_5.ofQRat q))
            ((MultiQuad (removeIdx [2, 3, 5] (ListIdx.there (ListIdx.there ListIdx.here)))
              (indepList_remove indepList_2_3_5 (ListIdx.there (ListIdx.there ListIdx.here)))).ofQRat q)) :=
  multiQuad_no_qrat_anchored_collapse_dropAny indepList_2_3_5 (ListIdx.there (ListIdx.there ListIdx.here))

theorem no_collapse_8D_to_1D :
    ¬ ∃ r : Q_2_3_5.K → QRat,
        (∀ x y, Q_2_3_5.lt x y → QRatField.le (r x) (r y)) ∧
        (∀ q : QRat, QRat.eq (r (Q_2_3_5.ofQRat q)) q) :=
  multiQuad_no_order_retraction_to_QRat indepList_2_3_5

theorem galois_2_3_5_card : (enumMasks [2, 3, 5]).length = 8 :=
  enumMasks_length [2, 3, 5]

/-! ## Section 5: Load-bearing negative controls -/

/-- Negative control 1 (density_needed):
    Without density, a strict gap CAN admit a monotone retraction (Z into Z x Bool). -/
theorem density_needed :
    ∃ (emb : Nat → Nat × Bool) (r : Nat × Bool → Nat),
      (∀ x y : Nat × Bool,
        (NatLt x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true)) →
        (NatLt (r x) (r y) ∨ r x = r y)) ∧
      (∀ n : Nat, r (emb n) = n) ∧
      (∃ g : Nat × Bool, ∀ n : Nat, emb n ≠ g) := by
  refine ⟨fun n => (n, false), fun p => p.1, ?_, ?_, ?_⟩
  · intro x y h
    match h with
    | Or.inl hlt => exact Or.inl hlt
    | Or.inr ⟨heq, _, _⟩ => exact Or.inr heq
  · intro n; rfl
  · refine ⟨(0, true), ?_⟩
    intro n h
    exact Bool.noConfusion (congrArg Prod.snd h)

/-- Negative control 2 (ext_retract_needed):
    Dropping the anchoring/retraction hypothesis admits a trivial monotone map on any QExt F d. -/
theorem ext_retract_needed (F : OrderedSetoidField) {d : Nat} (hnd : F.NoFieldSqrt d) :
    ∃ r : (QExt F d hnd).K → F.K,
      ∀ x y, (QExt F d hnd).lt x y → F.le (r x) (r y) :=
  ⟨fun _ => F.zero, fun _ _ _ => Or.inr (F.eq_refl F.zero)⟩

/-- Negative control 3 (ext_mono_needed):
    Dropping monotonicity admits an exact F-anchored retraction on any QExt F d. -/
theorem ext_mono_needed (F : OrderedSetoidField) {d : Nat} (hnd : F.NoFieldSqrt d) :
    ∃ r : (QExt F d hnd).K → F.K,
      ∀ q : F.K, F.eq (r (ExtPair.emb F q)) q :=
  ⟨fun x => x.u, fun q => F.eq_refl q⟩

end MultiquadraticTower
