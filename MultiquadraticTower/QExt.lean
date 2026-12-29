import MultiquadraticTower.OrderedSetoidField

/-!
  MultiquadraticTower.QExt —
  Single parametric quadratic ordered-field extension QExt F d hnd over ANY
  F : OrderedSetoidField with F.NoFieldSqrt d.
  Proves ONCE:
  1. Field laws, norm/inverse, 3-branch polynomial norm dominance, pos_add, mul_pos.
  2. Exact Boolean order oracle posBool / ltBool + soundness.
  3. Constructive density over F (ext_dense_base) and over QRat (ext_dense_qrat).
  4. Countability preservation (encodeExt_inj).
  5. Besicovitch lifting lemma (noFieldSqrt_lift): if a, b, a*b are non-squares in F,
     then b remains a non-square in QExt F a.
  6. Parametric sign-flip field automorphism lifting (FieldAuto & liftAuto).
-/

namespace MultiquadraticTower

set_option genInjectivity false in
structure ExtPair (K : Type) where
  u : K
  v : K

namespace ExtPair

variable (F : OrderedSetoidField)

def zero : ExtPair F.K := ⟨F.zero, F.zero⟩
def one : ExtPair F.K := ⟨F.one, F.zero⟩
def emb (u : F.K) : ExtPair F.K := ⟨u, F.zero⟩
def gen : ExtPair F.K := ⟨F.zero, F.one⟩
def ofQRat (q : QRat) : ExtPair F.K := emb F (F.ofQRat q)

def add (x y : ExtPair F.K) : ExtPair F.K := ⟨F.add x.u y.u, F.add x.v y.v⟩
def neg (x : ExtPair F.K) : ExtPair F.K := ⟨F.neg x.u, F.neg x.v⟩
def sub (x y : ExtPair F.K) : ExtPair F.K := add F x (neg F y)

def mul (d : Nat) (x y : ExtPair F.K) : ExtPair F.K :=
  ⟨F.add (F.mul x.u y.u) (F.mul (F.ofNat d) (F.mul x.v y.v)),
   F.add (F.mul x.u y.v) (F.mul x.v y.u)⟩

def conj (x : ExtPair F.K) : ExtPair F.K := ⟨x.u, F.neg x.v⟩

def norm (d : Nat) (x : ExtPair F.K) : F.K :=
  F.sub (F.mul x.u x.u) (F.mul (F.ofNat d) (F.mul x.v x.v))

def inv (d : Nat) (x : ExtPair F.K) : ExtPair F.K :=
  let ninv := F.inv (norm F d x)
  ⟨F.mul x.u ninv, F.mul (F.neg x.v) ninv⟩

def eq (x y : ExtPair F.K) : Prop := F.eq x.u y.u ∧ F.eq x.v y.v

def encode (x : ExtPair F.K) : Nat := pairNat (F.encode x.u) (F.encode x.v)

theorem encode_inj {x y : ExtPair F.K} (h : encode F x = encode F y) : x = y := by
  match x, y with
  | ⟨u1, v1⟩, ⟨u2, v2⟩ =>
    have hp : F.encode u1 = F.encode u2 ∧ F.encode v1 = F.encode v2 := pairNat_injective h
    have hu : u1 = u2 := F.encode_inj hp.1
    have hv : v1 = v2 := F.encode_inj hp.2
    rw [hu, hv]

/-! ## Section 1: Equivalence, congruences, and field laws -/

theorem eq_refl (x : ExtPair F.K) : eq F x x := ⟨F.eq_refl x.u, F.eq_refl x.v⟩

theorem eq_symm {x y : ExtPair F.K} (h : eq F x y) : eq F y x := ⟨F.eq_symm h.1, F.eq_symm h.2⟩

theorem eq_trans {x y z : ExtPair F.K} (h1 : eq F x y) (h2 : eq F y z) : eq F x z :=
  ⟨F.eq_trans h1.1 h2.1, F.eq_trans h1.2 h2.2⟩

theorem add_congr {x1 x2 y1 y2 : ExtPair F.K} (hx : eq F x1 x2) (hy : eq F y1 y2) :
    eq F (add F x1 y1) (add F x2 y2) :=
  ⟨F.add_congr hx.1 hy.1, F.add_congr hx.2 hy.2⟩

theorem neg_congr {x y : ExtPair F.K} (h : eq F x y) : eq F (neg F x) (neg F y) :=
  ⟨F.neg_congr h.1, F.neg_congr h.2⟩

theorem sub_congr {x1 x2 y1 y2 : ExtPair F.K} (hx : eq F x1 x2) (hy : eq F y1 y2) :
    eq F (sub F x1 y1) (sub F x2 y2) :=
  add_congr F hx (neg_congr F hy)

theorem mul_congr (d : Nat) {x1 x2 y1 y2 : ExtPair F.K} (hx : eq F x1 x2) (hy : eq F y1 y2) :
    eq F (mul F d x1 y1) (mul F d x2 y2) :=
  ⟨F.add_congr (F.mul_congr hx.1 hy.1)
      (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_congr hx.2 hy.2)),
   F.add_congr (F.mul_congr hx.1 hy.2) (F.mul_congr hx.2 hy.1)⟩

theorem norm_congr (d : Nat) {x y : ExtPair F.K} (h : eq F x y) :
    F.eq (norm F d x) (norm F d y) :=
  F.sub_congr (F.mul_congr h.1 h.1)
    (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_congr h.2 h.2))

theorem add_comm (x y : ExtPair F.K) : eq F (add F x y) (add F y x) :=
  ⟨F.add_comm x.u y.u, F.add_comm x.v y.v⟩

theorem add_assoc (x y z : ExtPair F.K) : eq F (add F (add F x y) z) (add F x (add F y z)) :=
  ⟨F.add_assoc x.u y.u z.u, F.add_assoc x.v y.v z.v⟩

theorem add_zero (x : ExtPair F.K) : eq F (add F x (zero F)) x :=
  ⟨F.add_zero x.u, F.add_zero x.v⟩

theorem zero_add (x : ExtPair F.K) : eq F (add F (zero F) x) x :=
  ⟨F.zero_add x.u, F.zero_add x.v⟩

theorem add_neg_self (x : ExtPair F.K) : eq F (add F x (neg F x)) (zero F) :=
  ⟨F.add_neg_self x.u, F.add_neg_self x.v⟩

theorem sub_self (x : ExtPair F.K) : eq F (sub F x x) (zero F) := add_neg_self F x

theorem neg_add (x y : ExtPair F.K) : eq F (neg F (add F x y)) (add F (neg F x) (neg F y)) :=
  ⟨F.neg_add x.u y.u, F.neg_add x.v y.v⟩

theorem mul_comm (d : Nat) (x y : ExtPair F.K) : eq F (mul F d x y) (mul F d y x) :=
  ⟨F.add_congr (F.mul_comm x.u y.u)
      (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_comm x.v y.v)),
   F.eq_trans (F.add_comm (F.mul x.u y.v) (F.mul x.v y.u))
      (F.add_congr (F.mul_comm x.v y.u) (F.mul_comm x.u y.v))⟩

theorem mul_one (d : Nat) (x : ExtPair F.K) : eq F (mul F d x (one F)) x :=
  ⟨F.eq_trans
      (F.add_congr (F.mul_one x.u)
        (F.eq_trans (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_zero x.v)) (F.mul_zero (F.ofNat d))))
      (F.add_zero x.u),
   F.eq_trans (F.add_congr (F.mul_zero x.u) (F.mul_one x.v)) (F.zero_add x.v)⟩

theorem one_mul (d : Nat) (x : ExtPair F.K) : eq F (mul F d (one F) x) x :=
  eq_trans F (mul_comm F d (one F) x) (mul_one F d x)

theorem mul_zero (d : Nat) (x : ExtPair F.K) : eq F (mul F d x (zero F)) (zero F) :=
  ⟨F.eq_trans
      (F.add_congr (F.mul_zero x.u)
        (F.eq_trans (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_zero x.v)) (F.mul_zero (F.ofNat d))))
      (F.add_zero F.zero),
   F.eq_trans (F.add_congr (F.mul_zero x.u) (F.mul_zero x.v)) (F.add_zero F.zero)⟩

theorem zero_mul (d : Nat) (x : ExtPair F.K) : eq F (mul F d (zero F) x) (zero F) :=
  eq_trans F (mul_comm F d (zero F) x) (mul_zero F d x)

theorem mul_add (d : Nat) (x y z : ExtPair F.K) :
    eq F (mul F d x (add F y z)) (add F (mul F d x y) (mul F d x z)) := by
  let D := F.ofNat d
  constructor
  · have t1 := F.mul_add x.u y.u z.u
    have t2 := F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_add x.v y.v z.v))
      (F.mul_add D (F.mul x.v y.v) (F.mul x.v z.v))
    exact F.eq_trans (F.add_congr t1 t2) (F.add_add_add_comm _ _ _ _)
  · exact F.eq_trans (F.add_congr (F.mul_add x.u y.v z.v) (F.mul_add x.v y.u z.u))
      (F.add_add_add_comm _ _ _ _)

theorem add_mul (d : Nat) (x y z : ExtPair F.K) :
    eq F (mul F d (add F x y) z) (add F (mul F d x z) (mul F d y z)) :=
  eq_trans F (mul_comm F d (add F x y) z)
    (eq_trans F (mul_add F d z x y) (add_congr F (mul_comm F d z x) (mul_comm F d z y)))

theorem mul_assoc (d : Nat) (x y z : ExtPair F.K) :
    eq F (mul F d (mul F d x y) z) (mul F d x (mul F d y z)) := by
  let D := F.ofNat d
  constructor
  · have eL := F.add_congr
      (F.eq_trans (F.add_mul _ _ z.u)
        (F.add_congr (F.mul_assoc x.u y.u z.u)
          (F.eq_trans (F.mul_assoc D (F.mul x.v y.v) z.u)
            (F.mul_congr (F.eq_refl D) (F.mul_assoc x.v y.v z.u)))))
      (F.eq_trans (F.mul_congr (F.eq_refl D) (F.add_mul _ _ z.v))
        (F.eq_trans (F.mul_add D _ _)
          (F.add_congr
            (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_assoc x.u y.v z.v))
              (F.mul_left_comm D x.u (F.mul y.v z.v)))
            (F.mul_congr (F.eq_refl D) (F.mul_assoc x.v y.u z.v)))))
    have eR := F.add_congr
      (F.mul_add x.u (F.mul y.u z.u) (F.mul D (F.mul y.v z.v)))
      (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_add x.v _ _))
        (F.mul_add D (F.mul x.v (F.mul y.u z.v)) (F.mul x.v (F.mul y.v z.u))))
    exact F.eq_trans eL
      (F.eq_trans (F.add_add_add_comm _ _ _ _)
        (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_comm _ _)) (F.eq_symm eR)))
  · have eL := F.add_congr
      (F.eq_trans (F.add_mul _ _ z.v)
        (F.add_congr (F.mul_assoc x.u y.u z.v)
          (F.eq_trans (F.mul_assoc D (F.mul x.v y.v) z.v)
            (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_assoc x.v y.v z.v))
              (F.mul_left_comm D x.v (F.mul y.v z.v))))))
      (F.eq_trans (F.add_mul _ _ z.u)
        (F.add_congr (F.mul_assoc x.u y.v z.u) (F.mul_assoc x.v y.u z.u)))
    have eR := F.add_congr
      (F.mul_add x.u (F.mul y.u z.v) (F.mul y.v z.u))
      (F.mul_add x.v (F.mul y.u z.u) (F.mul D (F.mul y.v z.v)))
    exact F.eq_trans eL
      (F.eq_trans (F.add_add_add_comm _ _ _ _)
        (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_comm _ _)) (F.eq_symm eR)))

theorem mul_neg_right (d : Nat) (x y : ExtPair F.K) :
    eq F (mul F d x (neg F y)) (neg F (mul F d x y)) := by
  let D := F.ofNat d
  constructor
  · exact F.eq_trans
      (F.add_congr (F.mul_neg x.u y.u)
        (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_neg x.v y.v)) (F.mul_neg D (F.mul x.v y.v))))
      (F.eq_symm (F.neg_add (F.mul x.u y.u) (F.mul D (F.mul x.v y.v))))
  · exact F.eq_trans (F.add_congr (F.mul_neg x.u y.v) (F.mul_neg x.v y.u))
      (F.eq_symm (F.neg_add (F.mul x.u y.v) (F.mul x.v y.u)))

theorem gen_mul_gen (d : Nat) : eq F (mul F d (gen F) (gen F)) (emb F (F.ofNat d)) :=
  ⟨F.eq_trans
      (F.add_congr (F.mul_zero F.zero)
        (F.eq_trans (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_one F.one)) (F.mul_one (F.ofNat d))))
      (F.zero_add (F.ofNat d)),
   F.eq_trans (F.add_congr (F.zero_mul F.one) (F.mul_zero F.one)) (F.add_zero F.zero)⟩

theorem emb_add (u1 u2 : F.K) : eq F (emb F (F.add u1 u2)) (add F (emb F u1) (emb F u2)) :=
  ⟨F.eq_refl _, F.eq_symm (F.add_zero F.zero)⟩

theorem emb_mul (d : Nat) (u1 u2 : F.K) :
    eq F (emb F (F.mul u1 u2)) (mul F d (emb F u1) (emb F u2)) :=
  ⟨F.eq_symm (F.eq_trans
      (F.add_congr (F.eq_refl _)
        (F.eq_trans (F.mul_congr (F.eq_refl (F.ofNat d)) (F.mul_zero F.zero)) (F.mul_zero (F.ofNat d))))
      (F.add_zero _)),
   F.eq_symm (F.eq_trans (F.add_congr (F.mul_zero u1) (F.zero_mul u2)) (F.add_zero F.zero))⟩

theorem norm_eq_zero_iff {d : Nat} (hnd : F.NoFieldSqrt d) (x : ExtPair F.K) :
    F.eq (norm F d x) F.zero ↔ eq F x (zero F) := by
  let D := F.ofNat d
  constructor
  · intro hn
    have hsq : F.eq (F.mul x.u x.u) (F.mul D (F.mul x.v x.v)) :=
      F.eq_trans (F.eq_symm (F.sub_add_cancel (F.mul x.u x.u) (F.mul D (F.mul x.v x.v))))
        (F.eq_trans (F.add_congr hn (F.eq_refl _)) (F.zero_add _))
    match F.pos_trichotomy x.v with
    | Or.inr (Or.inl hv0) =>
      have hu2 : F.eq (F.mul x.u x.u) F.zero :=
        F.eq_trans hsq
          (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_congr hv0 hv0))
            (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_zero F.zero)) (F.mul_zero D)))
      have hu0 : F.eq x.u F.zero :=
        match F.mul_eq_zero_iff.mp hu2 with
        | Or.inl h => h
        | Or.inr h => h
      exact ⟨hu0, hv0⟩
    | Or.inl hvp =>
      have hvne : ¬ F.eq x.v F.zero := F.pos_not_zero hvp
      let r := F.mul x.u (F.inv x.v)
      have hr2 : F.eq (F.mul r r) D := by
        have s1 := F.mul_mul_mul_comm x.u (F.inv x.v) x.u (F.inv x.v)
        have s2 := F.mul_congr hsq (F.eq_refl (F.mul (F.inv x.v) (F.inv x.v)))
        have s3 := F.eq_trans (F.mul_assoc D (F.mul x.v x.v) (F.mul (F.inv x.v) (F.inv x.v)))
          (F.mul_congr (F.eq_refl D)
            (F.eq_trans (F.mul_mul_mul_comm x.v x.v (F.inv x.v) (F.inv x.v))
              (F.eq_trans (F.mul_congr (F.mul_inv_cancel hvne) (F.mul_inv_cancel hvne)) (F.mul_one F.one))))
        exact F.eq_trans s1 (F.eq_trans s2 (F.eq_trans s3 (F.mul_one D)))
      exact False.elim (hnd r hr2)
    | Or.inr (Or.inr hvn) =>
      have hvne : ¬ F.eq x.v F.zero := fun h0 =>
        F.pos_not_zero hvn (F.eq_trans (F.neg_congr h0) F.neg_zero)
      let r := F.mul x.u (F.inv x.v)
      have hr2 : F.eq (F.mul r r) D := by
        have s1 := F.mul_mul_mul_comm x.u (F.inv x.v) x.u (F.inv x.v)
        have s2 := F.mul_congr hsq (F.eq_refl (F.mul (F.inv x.v) (F.inv x.v)))
        have s3 := F.eq_trans (F.mul_assoc D (F.mul x.v x.v) (F.mul (F.inv x.v) (F.inv x.v)))
          (F.mul_congr (F.eq_refl D)
            (F.eq_trans (F.mul_mul_mul_comm x.v x.v (F.inv x.v) (F.inv x.v))
              (F.eq_trans (F.mul_congr (F.mul_inv_cancel hvne) (F.mul_inv_cancel hvne)) (F.mul_one F.one))))
        exact F.eq_trans s1 (F.eq_trans s2 (F.eq_trans s3 (F.mul_one D)))
      exact False.elim (hnd r hr2)
  · intro hx
    have h0 := norm_congr F d hx
    have hz : F.eq (norm F d (zero F)) F.zero :=
      F.eq_trans (F.sub_congr (F.mul_zero F.zero)
        (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_zero F.zero)) (F.mul_zero D)))
        (F.sub_self F.zero)
    exact F.eq_trans h0 hz

theorem mul_inv_cancel {d : Nat} (hnd : F.NoFieldSqrt d) {x : ExtPair F.K}
    (hx : ¬ eq F x (zero F)) : eq F (mul F d x (inv F d x)) (one F) := by
  let D := F.ofNat d
  have hn : ¬ F.eq (norm F d x) F.zero := fun h0 => hx ((norm_eq_zero_iff F hnd x).mp h0)
  let ninv := F.inv (norm F d x)
  constructor
  · have t1 : F.eq (F.mul x.u (F.mul x.u ninv)) (F.mul (F.mul x.u x.u) ninv) :=
      F.eq_symm (F.mul_assoc x.u x.u ninv)
    have t2 : F.eq (F.mul D (F.mul x.v (F.mul (F.neg x.v) ninv)))
                   (F.mul (F.neg (F.mul D (F.mul x.v x.v))) ninv) := by
      have s1 := F.mul_congr (F.eq_refl D)
        (F.eq_trans (F.eq_symm (F.mul_assoc x.v (F.neg x.v) ninv))
          (F.mul_congr (F.mul_neg x.v x.v) (F.eq_refl ninv)))
      have s2 := F.eq_trans (F.eq_symm (F.mul_assoc D (F.neg (F.mul x.v x.v)) ninv))
        (F.mul_congr (F.mul_neg D (F.mul x.v x.v)) (F.eq_refl ninv))
      exact F.eq_trans s1 s2
    exact F.eq_trans (F.add_congr t1 t2)
      (F.eq_trans (F.eq_symm (F.add_mul _ _ ninv)) (F.mul_inv_cancel hn))
  · have t1 : F.eq (F.mul x.u (F.mul (F.neg x.v) ninv))
                   (F.neg (F.mul (F.mul x.u x.v) ninv)) :=
      F.eq_trans (F.eq_symm (F.mul_assoc x.u (F.neg x.v) ninv))
        (F.eq_trans (F.mul_congr (F.mul_neg x.u x.v) (F.eq_refl ninv))
          (F.neg_mul (F.mul x.u x.v) ninv))
    have t2 : F.eq (F.mul x.v (F.mul x.u ninv)) (F.mul (F.mul x.u x.v) ninv) :=
      F.eq_trans (F.eq_symm (F.mul_assoc x.v x.u ninv))
        (F.mul_congr (F.mul_comm x.v x.u) (F.eq_refl ninv))
    exact F.eq_trans (F.add_congr t1 t2) (F.neg_add_self _)

/-! ## Section 2: 3-branch polynomial norm dominance, pos_add, and mul_pos -/

def Pos (d : Nat) (x : ExtPair F.K) : Prop :=
  (F.nonneg x.u ∧ F.nonneg x.v ∧ (F.Pos x.u ∨ F.Pos x.v))
  ∨ (F.Pos x.u ∧ F.lt x.v F.zero ∧
      F.lt (F.mul (F.ofNat d) (F.mul x.v x.v)) (F.mul x.u x.u))
  ∨ (F.lt x.u F.zero ∧ F.Pos x.v ∧
      F.lt (F.mul x.u x.u) (F.mul (F.ofNat d) (F.mul x.v x.v)))

def lt (d : Nat) (x y : ExtPair F.K) : Prop := Pos F d (sub F y x)

theorem pos_congr (d : Nat) {x y : ExtPair F.K} (h : eq F x y) (hx : Pos F d x) : Pos F d y := by
  let D := F.ofNat d
  match hx with
  | Or.inl ⟨hu, hv, huv⟩ =>
    exact Or.inl ⟨F.nonneg_congr h.1 hu, F.nonneg_congr h.2 hv,
      match huv with
      | Or.inl hpu => Or.inl (F.pos_congr h.1 hpu)
      | Or.inr hpv => Or.inr (F.pos_congr h.2 hpv)⟩
  | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
    exact Or.inr (Or.inl ⟨F.pos_congr h.1 hu, F.lt_congr h.2 (F.eq_refl F.zero) hv,
      F.lt_congr (F.mul_congr (F.eq_refl D) (F.mul_congr h.2 h.2)) (F.mul_congr h.1 h.1) hdom⟩)
  | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
    exact Or.inr (Or.inr ⟨F.lt_congr h.1 (F.eq_refl F.zero) hu, F.pos_congr h.2 hv,
      F.lt_congr (F.mul_congr h.1 h.1) (F.mul_congr (F.eq_refl D) (F.mul_congr h.2 h.2)) hdom⟩)

theorem lt_congr (d : Nat) {x1 x2 y1 y2 : ExtPair F.K}
    (hx : eq F x1 x2) (hy : eq F y1 y2) (h : lt F d x1 y1) : lt F d x2 y2 :=
  pos_congr F d (sub_congr F hy hx) h

theorem pos_not_zero (d : Nat) {x : ExtPair F.K} (h : Pos F d x) : ¬ eq F x (zero F) := by
  intro hz
  have hz' : Pos F d (zero F) := pos_congr F d hz h
  match hz' with
  | Or.inl ⟨_, _, Or.inl hpu⟩ => exact F.lt_irrefl F.zero hpu
  | Or.inl ⟨_, _, Or.inr hpv⟩ => exact F.lt_irrefl F.zero hpv
  | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact F.lt_irrefl F.zero hpu
  | Or.inr (Or.inr ⟨_, hpv, _⟩) => exact F.lt_irrefl F.zero hpv

theorem pos_trichotomy {d : Nat} (hnd : F.NoFieldSqrt d) (z : ExtPair F.K) :
    Pos F d z ∨ eq F z (zero F) ∨ Pos F d (neg F z) := by
  let D := F.ofNat d
  have hsq_ne : ∀ (u v : F.K), ¬ F.eq v F.zero →
      ¬ F.eq (F.mul u u) (F.mul D (F.mul v v)) := by
    intro u v hv hsq
    have hnorm : F.eq (norm F d ⟨u, v⟩) F.zero :=
      F.eq_trans (F.sub_congr hsq (F.eq_refl _)) (F.sub_self _)
    exact hv ((norm_eq_zero_iff F hnd ⟨u, v⟩).mp hnorm).2
  match F.pos_trichotomy z.u, F.pos_trichotomy z.v with
  | Or.inr (Or.inl hu0), Or.inr (Or.inl hv0) => exact Or.inr (Or.inl ⟨hu0, hv0⟩)
  | Or.inl hpu, Or.inr (Or.inl hv0) => exact Or.inl (Or.inl ⟨Or.inl hpu, Or.inr hv0, Or.inl hpu⟩)
  | Or.inr (Or.inl hu0), Or.inl hpv => exact Or.inl (Or.inl ⟨Or.inr hu0, Or.inl hpv, Or.inr hpv⟩)
  | Or.inl hpu, Or.inl hpv => exact Or.inl (Or.inl ⟨Or.inl hpu, Or.inl hpv, Or.inl hpu⟩)
  | Or.inr (Or.inr hnu), Or.inr (Or.inl hv0) =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl hnu, Or.inr (F.eq_trans (F.neg_congr hv0) F.neg_zero), Or.inl hnu⟩))
  | Or.inr (Or.inl hu0), Or.inr (Or.inr hnv) =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (F.eq_trans (F.neg_congr hu0) F.neg_zero), Or.inl hnv, Or.inr hnv⟩))
  | Or.inr (Or.inr hnu), Or.inr (Or.inr hnv) =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl hnu, Or.inl hnv, Or.inl hnu⟩))
  | Or.inl hpu, Or.inr (Or.inr hnv) =>
    have hvlt : F.lt z.v F.zero := (F.neg_pos_iff z.v).mp hnv
    have hvne : ¬ F.eq z.v F.zero := fun h0 =>
      F.pos_not_zero hnv (F.eq_trans (F.neg_congr h0) F.neg_zero)
    match F.trichotomy (F.mul D (F.mul z.v z.v)) (F.mul z.u z.u) with
    | Or.inl hdom => exact Or.inl (Or.inr (Or.inl ⟨hpu, hvlt, hdom⟩))
    | Or.inr (Or.inl heq) => exact False.elim (hsq_ne z.u z.v hvne (F.eq_symm heq))
    | Or.inr (Or.inr hdom) =>
      have hult : F.lt (F.neg z.u) F.zero :=
        F.lt_congr (F.eq_refl _) F.neg_zero ((F.neg_lt_neg_iff F.zero z.u).mpr hpu)
      have hdom' : F.lt (F.mul (F.neg z.u) (F.neg z.u)) (F.mul D (F.mul (F.neg z.v) (F.neg z.v))) :=
        F.lt_congr (F.eq_symm (F.neg_mul_neg z.u z.u))
          (F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg z.v z.v))) hdom
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hult, hnv, hdom'⟩)))
  | Or.inr (Or.inr hnu), Or.inl hpv =>
    have hult : F.lt z.u F.zero := (F.neg_pos_iff z.u).mp hnu
    have hvne : ¬ F.eq z.v F.zero := F.pos_not_zero hpv
    match F.trichotomy (F.mul z.u z.u) (F.mul D (F.mul z.v z.v)) with
    | Or.inl hdom => exact Or.inl (Or.inr (Or.inr ⟨hult, hpv, hdom⟩))
    | Or.inr (Or.inl heq) => exact False.elim (hsq_ne z.u z.v hvne heq)
    | Or.inr (Or.inr hdom) =>
      have hvlt : F.lt (F.neg z.v) F.zero :=
        F.lt_congr (F.eq_refl _) F.neg_zero ((F.neg_lt_neg_iff F.zero z.v).mpr hpv)
      have hdom' : F.lt (F.mul D (F.mul (F.neg z.v) (F.neg z.v))) (F.mul (F.neg z.u) (F.neg z.u)) :=
        F.lt_congr (F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg z.v z.v)))
          (F.eq_symm (F.neg_mul_neg z.u z.u)) hdom
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnu, hvlt, hdom'⟩)))

/-- Generalized polynomial dominance certificate over any OrderedSetoidField F. -/
theorem dominance_mul_lt (d : Nat) {U B A V : F.K}
    (hU : F.Pos U) (hB : F.Pos B) (_ : F.Pos A) (hV : F.Pos V)
    (h1 : F.lt (F.mul (F.ofNat d) (F.mul B B)) (F.mul U U))
    (h2 : F.lt (F.mul A A) (F.mul (F.ofNat d) (F.mul V V))) :
    F.lt (F.mul A B) (F.mul U V) := by
  let D := F.ofNat d
  have hp1 := (F.lt_iff_pos_sub _ _).mp h1
  have hp2 := (F.lt_iff_pos_sub _ _).mp h2
  have hsum : F.Pos
      (F.add (F.mul (F.sub (F.mul U U) (F.mul D (F.mul B B))) (F.mul V V))
             (F.mul (F.sub (F.mul D (F.mul V V)) (F.mul A A)) (F.mul B B))) :=
    F.pos_add (F.mul_pos hp1 (F.mul_pos hV hV)) (F.mul_pos hp2 (F.mul_pos hB hB))
  have hid : F.eq
      (F.add (F.mul (F.sub (F.mul U U) (F.mul D (F.mul B B))) (F.mul V V))
             (F.mul (F.sub (F.mul D (F.mul V V)) (F.mul A A)) (F.mul B B)))
      (F.sub (F.mul (F.mul U V) (F.mul U V)) (F.mul (F.mul A B) (F.mul A B))) := by
    have t1 := F.sub_mul (F.mul U U) (F.mul D (F.mul B B)) (F.mul V V)
    have t2 := F.sub_mul (F.mul D (F.mul V V)) (F.mul A A) (F.mul B B)
    have midEq : F.eq (F.mul (F.mul D (F.mul B B)) (F.mul V V))
                      (F.mul (F.mul D (F.mul V V)) (F.mul B B)) :=
      F.eq_trans (F.mul_assoc D (F.mul B B) (F.mul V V))
        (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_comm (F.mul B B) (F.mul V V)))
          (F.eq_symm (F.mul_assoc D (F.mul V V) (F.mul B B))))
    have t3 := F.eq_trans (F.add_congr t1 t2)
      (F.eq_trans (F.add_congr (F.sub_congr (F.eq_refl _) midEq) (F.eq_refl _))
        (F.sub_cancel_mid _ _ _))
    exact F.eq_trans t3
      (F.sub_congr (F.eq_symm (F.mul_mul_mul_comm U V U V))
        (F.eq_symm (F.mul_mul_mul_comm A B A B)))
  exact F.lt_of_sq_lt_sq (Or.inl (F.mul_pos hU hV))
    ((F.lt_iff_pos_sub _ _).mpr (F.pos_congr hid hsum))

theorem sq_add_bound_lt (d : Nat) {p1 q1 p2 q2 : F.K}
    (_ : F.nonneg p1) (hq1 : F.nonneg q1) (_ : F.nonneg p2) (hq2 : F.nonneg q2)
    (h1 : F.le (F.mul p1 p1) (F.mul (F.ofNat d) (F.mul q1 q1)))
    (h2 : F.lt (F.mul p2 p2) (F.mul (F.ofNat d) (F.mul q2 q2))) :
    F.lt (F.mul (F.add p1 p2) (F.add p1 p2))
         (F.mul (F.ofNat d) (F.mul (F.add q1 q2) (F.add q1 q2))) := by
  let D := F.ofNat d
  have hD_nn := F.ofNat_nonneg d
  have h2_nn := F.ofNat_nonneg 2
  have hcross_sq : F.le (F.mul (F.mul p1 p2) (F.mul p1 p2))
                        (F.mul (F.mul D (F.mul q1 q2)) (F.mul D (F.mul q1 q2))) := by
    have m1 := F.mul_le_mul_of_nonneg_right (F.sq_nonneg p2) h1
    have m2 : F.le (F.mul (F.mul D (F.mul q1 q1)) (F.mul p2 p2))
                   (F.mul (F.mul D (F.mul q1 q1)) (F.mul D (F.mul q2 q2))) :=
      F.le_congr (F.mul_comm _ _) (F.mul_comm _ _)
        (F.mul_le_mul_of_nonneg_right (F.mul_nonneg hD_nn (F.sq_nonneg q1)) (Or.inl h2))
    have eL := F.mul_mul_mul_comm p1 p2 p1 p2
    have eR : F.eq (F.mul (F.mul D (F.mul q1 q1)) (F.mul D (F.mul q2 q2)))
                   (F.mul (F.mul D (F.mul q1 q2)) (F.mul D (F.mul q1 q2))) :=
      F.eq_trans (F.mul_mul_mul_comm D (F.mul q1 q1) D (F.mul q2 q2))
        (F.eq_trans (F.mul_congr (F.eq_refl _) (F.eq_symm (F.mul_mul_mul_comm q1 q2 q1 q2)))
          (F.eq_symm (F.mul_mul_mul_comm D (F.mul q1 q2) D (F.mul q1 q2))))
    exact F.le_congr (F.eq_symm eL) eR (F.le_trans m1 m2)
  have hcross := F.le_of_sq_le (F.mul_nonneg hD_nn (F.mul_nonneg hq1 hq2)) hcross_sq
  have h2cross : F.le (F.mul (F.ofNat 2) (F.mul p1 p2))
                      (F.mul (F.ofNat 2) (F.mul D (F.mul q1 q2))) :=
    F.le_congr (F.mul_comm _ _) (F.mul_comm _ _) (F.mul_le_mul_of_nonneg_right h2_nn hcross)
  have hpart := F.le_trans (F.add_le_add_right _ h1) (F.add_le_add_left _ h2cross)
  have htot := F.lt_of_le_of_lt (F.add_le_add_right _ hpart) (F.add_lt_add_left _ h2)
  have eR : F.eq
      (F.add (F.add (F.mul D (F.mul q1 q1)) (F.mul (F.ofNat 2) (F.mul D (F.mul q1 q2))))
             (F.mul D (F.mul q2 q2)))
      (F.mul D (F.mul (F.add q1 q2) (F.add q1 q2))) := by
    have s1 := F.mul_congr (F.eq_refl D) (F.sq_add q1 q2)
    have s2 := F.mul_add D (F.add (F.mul q1 q1) (F.mul (F.ofNat 2) (F.mul q1 q2))) (F.mul q2 q2)
    have s3 := F.add_congr (F.mul_add D (F.mul q1 q1) (F.mul (F.ofNat 2) (F.mul q1 q2)))
      (F.eq_refl (F.mul D (F.mul q2 q2)))
    have s4 := F.add_congr
      (F.add_congr (F.eq_refl (F.mul D (F.mul q1 q1))) (F.mul_left_comm D (F.ofNat 2) (F.mul q1 q2)))
      (F.eq_refl (F.mul D (F.mul q2 q2)))
    exact F.eq_symm (F.eq_trans s1 (F.eq_trans s2 (F.eq_trans s3 s4)))
  exact F.lt_congr (F.eq_symm (F.sq_add p1 p2)) eR htot

theorem sq_add_bound_gt (d : Nat) {p1 q1 p2 q2 : F.K}
    (hp1 : F.nonneg p1) (_ : F.nonneg q1) (hp2 : F.nonneg p2) (_ : F.nonneg q2)
    (h1 : F.le (F.mul (F.ofNat d) (F.mul q1 q1)) (F.mul p1 p1))
    (h2 : F.lt (F.mul (F.ofNat d) (F.mul q2 q2)) (F.mul p2 p2)) :
    F.lt (F.mul (F.ofNat d) (F.mul (F.add q1 q2) (F.add q1 q2)))
         (F.mul (F.add p1 p2) (F.add p1 p2)) := by
  let D := F.ofNat d
  have hD_nn := F.ofNat_nonneg d
  have h2_nn := F.ofNat_nonneg 2
  have hcross_sq : F.le (F.mul (F.mul D (F.mul q1 q2)) (F.mul D (F.mul q1 q2)))
                        (F.mul (F.mul p1 p2) (F.mul p1 p2)) := by
    have m1 := F.mul_le_mul_of_nonneg_right (F.mul_nonneg hD_nn (F.sq_nonneg q2)) h1
    have m2 : F.le (F.mul (F.mul p1 p1) (F.mul D (F.mul q2 q2)))
                   (F.mul (F.mul p1 p1) (F.mul p2 p2)) :=
      F.le_congr (F.mul_comm _ _) (F.mul_comm _ _)
        (F.mul_le_mul_of_nonneg_right (F.sq_nonneg p1) (Or.inl h2))
    have eL : F.eq (F.mul (F.mul D (F.mul q1 q1)) (F.mul D (F.mul q2 q2)))
                   (F.mul (F.mul D (F.mul q1 q2)) (F.mul D (F.mul q1 q2))) :=
      F.eq_trans (F.mul_mul_mul_comm D (F.mul q1 q1) D (F.mul q2 q2))
        (F.eq_trans (F.mul_congr (F.eq_refl _) (F.eq_symm (F.mul_mul_mul_comm q1 q2 q1 q2)))
          (F.eq_symm (F.mul_mul_mul_comm D (F.mul q1 q2) D (F.mul q1 q2))))
    have eR := F.mul_mul_mul_comm p1 p2 p1 p2
    exact F.le_congr eL (F.eq_symm eR) (F.le_trans m1 m2)
  have hcross := F.le_of_sq_le (F.mul_nonneg hp1 hp2) hcross_sq
  have h2cross : F.le (F.mul (F.ofNat 2) (F.mul D (F.mul q1 q2)))
                      (F.mul (F.ofNat 2) (F.mul p1 p2)) :=
    F.le_congr (F.mul_comm _ _) (F.mul_comm _ _) (F.mul_le_mul_of_nonneg_right h2_nn hcross)
  have hpart := F.le_trans (F.add_le_add_right _ h1) (F.add_le_add_left _ h2cross)
  have htot := F.lt_of_le_of_lt (F.add_le_add_right _ hpart) (F.add_lt_add_left _ h2)
  have eL : F.eq
      (F.add (F.add (F.mul D (F.mul q1 q1)) (F.mul (F.ofNat 2) (F.mul D (F.mul q1 q2))))
             (F.mul D (F.mul q2 q2)))
      (F.mul D (F.mul (F.add q1 q2) (F.add q1 q2))) := by
    have s1 := F.mul_congr (F.eq_refl D) (F.sq_add q1 q2)
    have s2 := F.mul_add D (F.add (F.mul q1 q1) (F.mul (F.ofNat 2) (F.mul q1 q2))) (F.mul q2 q2)
    have s3 := F.add_congr (F.mul_add D (F.mul q1 q1) (F.mul (F.ofNat 2) (F.mul q1 q2)))
      (F.eq_refl (F.mul D (F.mul q2 q2)))
    have s4 := F.add_congr
      (F.add_congr (F.eq_refl (F.mul D (F.mul q1 q1))) (F.mul_left_comm D (F.ofNat 2) (F.mul q1 q2)))
      (F.eq_refl (F.mul D (F.mul q2 q2)))
    exact F.eq_symm (F.eq_trans s1 (F.eq_trans s2 (F.eq_trans s3 s4)))
  exact F.lt_congr eL (F.eq_symm (F.sq_add p1 p2)) htot

theorem pos_add_nonneg_left (d : Nat) {x y : ExtPair F.K}
    (hxu : F.nonneg x.u) (hxv : F.nonneg x.v) (hy : Pos F d y) :
    Pos F d (add F x y) := by
  let D := F.ofNat d
  have hD_nn := F.ofNat_nonneg d
  match hy with
  | Or.inl ⟨hyu, hyv, hyuv⟩ =>
    exact Or.inl ⟨F.nonneg_add hxu hyu, F.nonneg_add hxv hyv,
      match hyuv with
      | Or.inl hpu => Or.inl (F.pos_congr (F.add_comm y.u x.u) (F.pos_add_nonneg hpu hxu))
      | Or.inr hpv => Or.inr (F.pos_congr (F.add_comm y.v x.v) (F.pos_add_nonneg hpv hxv))⟩
  | Or.inr (Or.inl ⟨hyu, hyv, hdom⟩) =>
    have hpu := F.pos_congr (F.add_comm y.u x.u) (F.pos_add_nonneg hyu hxu)
    match F.pos_trichotomy (F.add x.v y.v) with
    | Or.inr (Or.inl hv0) => exact Or.inl ⟨Or.inl hpu, Or.inr hv0, Or.inl hpu⟩
    | Or.inl hpv => exact Or.inl ⟨Or.inl hpu, Or.inl hpv, Or.inl hpu⟩
    | Or.inr (Or.inr hnv) =>
      have hvlt := (F.neg_pos_iff _).mp hnv
      have hnv_le : F.le (F.neg (F.add x.v y.v)) (F.neg y.v) := by
        have h1 : F.le y.v (F.add x.v y.v) :=
          F.le_congr (F.zero_add y.v) (F.eq_refl _)
            (F.add_le_add_right y.v ((F.nonneg_iff_zero_le x.v).mp hxv))
        exact match h1 with
          | Or.inl hlt => Or.inl ((F.neg_lt_neg_iff y.v (F.add x.v y.v)).mpr hlt)
          | Or.inr heq => Or.inr (F.neg_congr (F.eq_symm heq))
      have hsqv := F.le_congr (F.neg_mul_neg _ _) (F.neg_mul_neg _ _) (F.sq_le_sq_of_nonneg (Or.inl hnv) hnv_le)
      have hyu_le : F.le y.u (F.add x.u y.u) :=
        F.le_congr (F.zero_add y.u) (F.eq_refl _)
          (F.add_le_add_right y.u ((F.nonneg_iff_zero_le x.u).mp hxu))
      have hsqu := F.sq_le_sq_of_nonneg (Or.inl hyu) hyu_le
      have hdv := F.le_congr (F.mul_comm _ _) (F.mul_comm _ _) (F.mul_le_mul_of_nonneg_right hD_nn hsqv)
      exact Or.inr (Or.inl ⟨hpu, hvlt, F.lt_of_le_of_lt hdv (F.lt_of_lt_of_le hdom hsqu)⟩)
  | Or.inr (Or.inr ⟨hyu, hyv, hdom⟩) =>
    have hpv := F.pos_congr (F.add_comm y.v x.v) (F.pos_add_nonneg hyv hxv)
    match F.pos_trichotomy (F.add x.u y.u) with
    | Or.inr (Or.inl hu0) => exact Or.inl ⟨Or.inr hu0, Or.inl hpv, Or.inr hpv⟩
    | Or.inl hpu => exact Or.inl ⟨Or.inl hpu, Or.inl hpv, Or.inr hpv⟩
    | Or.inr (Or.inr hnu) =>
      have hult := (F.neg_pos_iff _).mp hnu
      have hnu_le : F.le (F.neg (F.add x.u y.u)) (F.neg y.u) := by
        have h1 : F.le y.u (F.add x.u y.u) :=
          F.le_congr (F.zero_add y.u) (F.eq_refl _)
            (F.add_le_add_right y.u ((F.nonneg_iff_zero_le x.u).mp hxu))
        exact match h1 with
          | Or.inl hlt => Or.inl ((F.neg_lt_neg_iff y.u (F.add x.u y.u)).mpr hlt)
          | Or.inr heq => Or.inr (F.neg_congr (F.eq_symm heq))
      have hsqu := F.le_congr (F.neg_mul_neg _ _) (F.neg_mul_neg _ _) (F.sq_le_sq_of_nonneg (Or.inl hnu) hnu_le)
      have hyv_le : F.le y.v (F.add x.v y.v) :=
        F.le_congr (F.zero_add y.v) (F.eq_refl _)
          (F.add_le_add_right y.v ((F.nonneg_iff_zero_le x.v).mp hxv))
      have hsqv := F.sq_le_sq_of_nonneg (Or.inl hyv) hyv_le
      have hdv := F.le_congr (F.mul_comm _ _) (F.mul_comm _ _) (F.mul_le_mul_of_nonneg_right hD_nn hsqv)
      exact Or.inr (Or.inr ⟨hult, hpv, F.lt_of_le_of_lt hsqu (F.lt_of_lt_of_le hdom hdv)⟩)

theorem pos_add_mixed (d : Nat) {U B A V : F.K}
    (hU : F.Pos U) (hB : F.Pos B) (hA : F.Pos A) (hV : F.Pos V)
    (h1 : F.lt (F.mul (F.ofNat d) (F.mul B B)) (F.mul U U))
    (h2 : F.lt (F.mul A A) (F.mul (F.ofNat d) (F.mul V V))) :
    Pos F d ⟨F.sub U A, F.sub V B⟩ := by
  let D := F.ofNat d
  have hUV := dominance_mul_lt F d hU hB hA hV h1 h2
  match F.trichotomy A U, F.trichotomy B V with
  | Or.inl hAU, Or.inl hBV =>
    have hp1 := (F.lt_iff_pos_sub A U).mp hAU
    have hp2 := (F.lt_iff_pos_sub B V).mp hBV
    exact Or.inl ⟨Or.inl hp1, Or.inl hp2, Or.inl hp1⟩
  | Or.inl hAU, Or.inr (Or.inl hBV) =>
    have hp1 := (F.lt_iff_pos_sub A U).mp hAU
    have h0 := F.eq_trans (F.sub_congr (F.eq_symm hBV) (F.eq_refl B)) (F.sub_self B)
    exact Or.inl ⟨Or.inl hp1, Or.inr h0, Or.inl hp1⟩
  | Or.inr (Or.inl hAU), Or.inl hBV =>
    have hp2 := (F.lt_iff_pos_sub B V).mp hBV
    have h0 := F.eq_trans (F.sub_congr (F.eq_symm hAU) (F.eq_refl A)) (F.sub_self A)
    exact Or.inl ⟨Or.inr h0, Or.inl hp2, Or.inr hp2⟩
  | Or.inr (Or.inl hAU), Or.inr (Or.inl hBV) =>
    exact False.elim (F.lt_irrefl (F.mul U V) (F.lt_congr (F.mul_congr hAU hBV) (F.eq_refl _) hUV))
  | Or.inr (Or.inl hAU), Or.inr (Or.inr hVB) =>
    have hlt := F.lt_congr (F.mul_congr hAU (F.eq_refl V)) (F.eq_refl (F.mul A B))
      (F.mul_lt_mul_of_pos_left hA hVB)
    exact False.elim (F.lt_irrefl (F.mul A B) (F.lt_trans hUV hlt))
  | Or.inr (Or.inr hUA), Or.inr (Or.inl hBV) =>
    have hlt := F.lt_congr (F.mul_congr (F.eq_refl U) hBV) (F.eq_refl (F.mul A B))
      (F.mul_lt_mul_of_pos_right hB hUA)
    exact False.elim (F.lt_irrefl (F.mul A B) (F.lt_trans hUV hlt))
  | Or.inr (Or.inr hUA), Or.inr (Or.inr hVB) =>
    exact False.elim (F.lt_irrefl (F.mul A B)
      (F.lt_trans hUV (F.lt_trans (F.mul_lt_mul_of_pos_right hV hUA) (F.mul_lt_mul_of_pos_left hA hVB))))
  | Or.inl hAU, Or.inr (Or.inr hVB) =>
    have hpAU := (F.lt_iff_pos_sub A U).mp hAU
    have hpVB := (F.lt_iff_pos_sub V B).mp hVB
    have hvlt := (F.neg_pos_iff (F.sub V B)).mp (F.pos_congr (F.eq_symm (F.neg_sub V B)) hpVB)
    have hdom : F.lt (F.mul D (F.mul (F.sub B V) (F.sub B V))) (F.mul (F.sub U A) (F.sub U A)) := by
      match F.trichotomy (F.mul D (F.mul (F.sub B V) (F.sub B V))) (F.mul (F.sub U A) (F.sub U A)) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have hle : F.le (F.mul (F.sub U A) (F.sub U A)) (F.mul D (F.mul (F.sub B V) (F.sub B V))) :=
          match hge with | Or.inl heq => Or.inr (F.eq_symm heq) | Or.inr hgt => Or.inl hgt
        have hbad := sq_add_bound_lt F d (Or.inl hpAU) (Or.inl hpVB) (Or.inl hA) (Or.inl hV) hle h2
        have hbad' : F.lt (F.mul U U) (F.mul D (F.mul B B)) :=
          F.lt_congr (F.mul_congr (F.sub_add_cancel U A) (F.sub_add_cancel U A))
            (F.mul_congr (F.eq_refl D) (F.mul_congr (F.sub_add_cancel B V) (F.sub_add_cancel B V))) hbad
        exact False.elim (F.lt_irrefl (F.mul U U) (F.lt_trans hbad' h1))
    have hdom' := F.lt_congr
      (F.mul_congr (F.eq_refl D)
        (F.eq_trans (F.mul_congr (F.eq_symm (F.neg_sub V B)) (F.eq_symm (F.neg_sub V B)))
          (F.neg_mul_neg (F.sub V B) (F.sub V B))))
      (F.eq_refl _) hdom
    exact Or.inr (Or.inl ⟨hpAU, hvlt, hdom'⟩)
  | Or.inr (Or.inr hUA), Or.inl hBV =>
    have hpUA := (F.lt_iff_pos_sub U A).mp hUA
    have hpBV := (F.lt_iff_pos_sub B V).mp hBV
    have hult := (F.neg_pos_iff (F.sub U A)).mp (F.pos_congr (F.eq_symm (F.neg_sub U A)) hpUA)
    have hdom : F.lt (F.mul (F.sub A U) (F.sub A U)) (F.mul D (F.mul (F.sub V B) (F.sub V B))) := by
      match F.trichotomy (F.mul (F.sub A U) (F.sub A U)) (F.mul D (F.mul (F.sub V B) (F.sub V B))) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have hle : F.le (F.mul D (F.mul (F.sub V B) (F.sub V B))) (F.mul (F.sub A U) (F.sub A U)) :=
          match hge with | Or.inl heq => Or.inr (F.eq_symm heq) | Or.inr hgt => Or.inl hgt
        have hbad := sq_add_bound_gt F d (Or.inl hpUA) (Or.inl hpBV) (Or.inl hU) (Or.inl hB) hle h1
        have hbad' : F.lt (F.mul D (F.mul V V)) (F.mul A A) :=
          F.lt_congr (F.mul_congr (F.eq_refl D) (F.mul_congr (F.sub_add_cancel V B) (F.sub_add_cancel V B)))
            (F.mul_congr (F.sub_add_cancel A U) (F.sub_add_cancel A U)) hbad
        exact False.elim (F.lt_irrefl (F.mul A A) (F.lt_trans h2 hbad'))
    have hdom' := F.lt_congr
      (F.eq_trans (F.mul_congr (F.eq_symm (F.neg_sub U A)) (F.eq_symm (F.neg_sub U A)))
        (F.neg_mul_neg (F.sub U A) (F.sub U A)))
      (F.eq_refl _) hdom
    exact Or.inr (Or.inr ⟨hult, hpBV, hdom'⟩)

theorem pos_add (d : Nat) {x y : ExtPair F.K} (hx : Pos F d x) (hy : Pos F d y) :
    Pos F d (add F x y) := by
  let D := F.ofNat d
  match hx with
  | Or.inl ⟨hxu, hxv, _⟩ => exact pos_add_nonneg_left F d hxu hxv hy
  | Or.inr (Or.inl ⟨hxu, hxv, hxdom⟩) =>
    match hy with
    | Or.inl ⟨hyu, hyv, _⟩ =>
      exact pos_congr F d (add_comm F y x) (pos_add_nonneg_left F d hyu hyv (Or.inr (Or.inl ⟨hxu, hxv, hxdom⟩)))
    | Or.inr (Or.inl ⟨hyu, hyv, hydom⟩) =>
      have hpu := F.pos_add hxu hyu
      have hnvx := (F.neg_pos_iff x.v).mpr hxv
      have hnvy := (F.neg_pos_iff y.v).mpr hyv
      have hvlt := (F.neg_pos_iff (F.add x.v y.v)).mp
        (F.pos_congr (F.eq_symm (F.neg_add x.v y.v)) (F.pos_add hnvx hnvy))
      have hxdom' : F.le (F.mul D (F.mul (F.neg x.v) (F.neg x.v))) (F.mul x.u x.u) :=
        Or.inl (F.lt_congr (F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg x.v x.v))) (F.eq_refl _) hxdom)
      have hydom' := F.lt_congr (F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg y.v y.v))) (F.eq_refl _) hydom
      have hdom := sq_add_bound_gt F d (Or.inl hxu) (Or.inl hnvx) (Or.inl hyu) (Or.inl hnvy) hxdom' hydom'
      have hdom' := F.lt_congr
        (F.mul_congr (F.eq_refl D)
          (F.eq_trans (F.mul_congr (F.eq_symm (F.neg_add x.v y.v)) (F.eq_symm (F.neg_add x.v y.v)))
            (F.neg_mul_neg (F.add x.v y.v) (F.add x.v y.v))))
        (F.eq_refl _) hdom
      exact Or.inr (Or.inl ⟨hpu, hvlt, hdom'⟩)
    | Or.inr (Or.inr ⟨hyu, hyv, hydom⟩) =>
      have hB := (F.neg_pos_iff x.v).mpr hxv
      have hA := (F.neg_pos_iff y.u).mpr hyu
      have h1 := F.lt_congr (F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg x.v x.v))) (F.eq_refl _) hxdom
      have h2 := F.lt_congr (F.eq_symm (F.neg_mul_neg y.u y.u)) (F.eq_refl _) hydom
      have hm := pos_add_mixed F d hxu hB hA hyv h1 h2
      have heq : eq F ⟨F.sub x.u (F.neg y.u), F.sub y.v (F.neg x.v)⟩ (add F x y) :=
        ⟨F.add_congr (F.eq_refl x.u) (F.neg_neg y.u),
         F.eq_trans (F.add_congr (F.eq_refl y.v) (F.neg_neg x.v)) (F.add_comm y.v x.v)⟩
      exact pos_congr F d heq hm
  | Or.inr (Or.inr ⟨hxu, hxv, hxdom⟩) =>
    match hy with
    | Or.inl ⟨hyu, hyv, _⟩ =>
      exact pos_congr F d (add_comm F y x) (pos_add_nonneg_left F d hyu hyv (Or.inr (Or.inr ⟨hxu, hxv, hxdom⟩)))
    | Or.inr (Or.inl ⟨hyu, hyv, hydom⟩) =>
      have hB := (F.neg_pos_iff y.v).mpr hyv
      have hA := (F.neg_pos_iff x.u).mpr hxu
      have h1 := F.lt_congr (F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg y.v y.v))) (F.eq_refl _) hydom
      have h2 := F.lt_congr (F.eq_symm (F.neg_mul_neg x.u x.u)) (F.eq_refl _) hxdom
      have hm := pos_add_mixed F d hyu hB hA hxv h1 h2
      have heq : eq F ⟨F.sub y.u (F.neg x.u), F.sub x.v (F.neg y.v)⟩ (add F x y) :=
        ⟨F.eq_trans (F.add_congr (F.eq_refl y.u) (F.neg_neg x.u)) (F.add_comm y.u x.u),
         F.add_congr (F.eq_refl x.v) (F.neg_neg y.v)⟩
      exact pos_congr F d heq hm
    | Or.inr (Or.inr ⟨hyu, hyv, hydom⟩) =>
      have hpv := F.pos_add hxv hyv
      have hnux := (F.neg_pos_iff x.u).mpr hxu
      have hnuy := (F.neg_pos_iff y.u).mpr hyu
      have hult := (F.neg_pos_iff (F.add x.u y.u)).mp
        (F.pos_congr (F.eq_symm (F.neg_add x.u y.u)) (F.pos_add hnux hnuy))
      have hxdom' : F.le (F.mul (F.neg x.u) (F.neg x.u)) (F.mul D (F.mul x.v x.v)) :=
        Or.inl (F.lt_congr (F.eq_symm (F.neg_mul_neg x.u x.u)) (F.eq_refl _) hxdom)
      have hydom' := F.lt_congr (F.eq_symm (F.neg_mul_neg y.u y.u)) (F.eq_refl _) hydom
      have hdom := sq_add_bound_lt F d (Or.inl hnux) (Or.inl hxv) (Or.inl hnuy) (Or.inl hyv) hxdom' hydom'
      have hdom' := F.lt_congr
        (F.eq_trans (F.mul_congr (F.eq_symm (F.neg_add x.u y.u)) (F.eq_symm (F.neg_add x.u y.u)))
          (F.neg_mul_neg (F.add x.u y.u) (F.add x.u y.u)))
        (F.eq_refl _) hdom
      exact Or.inr (Or.inr ⟨hult, hpv, hdom'⟩)

theorem pos_neg_false (d : Nat) {x : ExtPair F.K} (hp : Pos F d x) (hn : Pos F d (neg F x)) : False :=
  pos_not_zero F d (pos_add F d hp hn) (add_neg_self F x)

theorem lt_irrefl (d : Nat) (x : ExtPair F.K) : ¬ lt F d x x :=
  fun h => pos_not_zero F d h (sub_self F x)

theorem trichotomy {d : Nat} (hnd : F.NoFieldSqrt d) (x y : ExtPair F.K) :
    lt F d x y ∨ eq F x y ∨ lt F d y x := by
  match pos_trichotomy F hnd (sub F y x) with
  | Or.inl hp => exact Or.inl hp
  | Or.inr (Or.inl h0) =>
    have hxy : eq F y x :=
      eq_trans F (eq_symm F ⟨F.sub_add_cancel y.u x.u, F.sub_add_cancel y.v x.v⟩)
        (eq_trans F (add_congr F h0 (eq_refl F x)) (zero_add F x))
    exact Or.inr (Or.inl (eq_symm F hxy))
  | Or.inr (Or.inr hn) =>
    have heq : eq F (neg F (sub F y x)) (sub F x y) := ⟨F.neg_sub y.u x.u, F.neg_sub y.v x.v⟩
    exact Or.inr (Or.inr (pos_congr F d heq hn))

theorem lt_trans (d : Nat) {x y z : ExtPair F.K} (h1 : lt F d x y) (h2 : lt F d y z) :
    lt F d x z := by
  have hsum : Pos F d (add F (sub F z y) (sub F y x)) := pos_add F d h2 h1
  have heq : eq F (add F (sub F z y) (sub F y x)) (sub F z x) :=
    ⟨F.sub_cancel_mid z.u y.u x.u, F.sub_cancel_mid z.v y.v x.v⟩
  exact pos_congr F d heq hsum

theorem add_lt_add_left (d : Nat) (z : ExtPair F.K) {x y : ExtPair F.K} (h : lt F d x y) :
    lt F d (add F z x) (add F z y) := by
  have heq : eq F (sub F y x) (sub F (add F z y) (add F z x)) :=
    ⟨F.eq_symm (F.eq_trans (F.add_congr (F.eq_refl _) (F.neg_add z.u x.u))
        (F.eq_trans (F.add_add_add_comm z.u y.u (F.neg z.u) (F.neg x.u))
          (F.eq_trans (F.add_congr (F.add_neg_self z.u) (F.eq_refl _)) (F.zero_add _)))),
     F.eq_symm (F.eq_trans (F.add_congr (F.eq_refl _) (F.neg_add z.v x.v))
        (F.eq_trans (F.add_add_add_comm z.v y.v (F.neg z.v) (F.neg x.v))
          (F.eq_trans (F.add_congr (F.add_neg_self z.v) (F.eq_refl _)) (F.zero_add _))))⟩
  exact pos_congr F d heq h

theorem emb_lt (d : Nat) (u1 u2 : F.K) : F.lt u1 u2 ↔ lt F d (emb F u1) (emb F u2) := by
  have hv0 : F.eq (F.sub F.zero F.zero) F.zero := F.sub_self F.zero
  constructor
  · intro h
    have hp := (F.lt_iff_pos_sub u1 u2).mp h
    exact Or.inl ⟨Or.inl hp, Or.inr hv0, Or.inl hp⟩
  · intro h
    have heq : eq F (sub F (emb F u2) (emb F u1)) ⟨F.sub u2 u1, F.zero⟩ :=
      ⟨F.eq_refl (F.sub u2 u1), hv0⟩
    have h' : Pos F d ⟨F.sub u2 u1, F.zero⟩ := pos_congr F d heq h
    match h' with
    | Or.inl ⟨_, _, Or.inl hp⟩ => exact (F.lt_iff_pos_sub u1 u2).mpr hp
    | Or.inl ⟨_, _, Or.inr hp⟩ => exact False.elim (F.lt_irrefl F.zero hp)
    | Or.inr (Or.inl ⟨_, hvlt, _⟩) => exact False.elim (F.lt_irrefl F.zero hvlt)
    | Or.inr (Or.inr ⟨_, hpv, _⟩) => exact False.elim (F.lt_irrefl F.zero hpv)

theorem pos_scale (d : Nat) {q : F.K} (hq : F.Pos q) {y : ExtPair F.K} (hy : Pos F d y) :
    Pos F d (mul F d (emb F q) y) := by
  let D := F.ofNat d
  have heq : eq F (mul F d (emb F q) y) ⟨F.mul q y.u, F.mul q y.v⟩ :=
    ⟨F.eq_trans (F.add_congr (F.eq_refl _)
        (F.eq_trans (F.mul_congr (F.eq_refl D) (F.zero_mul y.v)) (F.mul_zero D)))
        (F.add_zero _),
     F.eq_trans (F.add_congr (F.eq_refl _) (F.zero_mul y.u)) (F.add_zero _)⟩
  have hq2 := F.mul_pos hq hq
  refine pos_congr F d (eq_symm F heq) ?_
  match hy with
  | Or.inl ⟨hu, hv, huv⟩ =>
    exact Or.inl ⟨F.mul_nonneg (Or.inl hq) hu, F.mul_nonneg (Or.inl hq) hv,
      match huv with
      | Or.inl hpu => Or.inl (F.mul_pos hq hpu)
      | Or.inr hpv => Or.inr (F.mul_pos hq hpv)⟩
  | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
    have hvlt := F.lt_congr (F.eq_refl _) (F.mul_zero q) (F.mul_lt_mul_of_pos_left hq hv)
    have hdom' := F.lt_congr
      (F.eq_trans (F.mul_left_comm (F.mul q q) D (F.mul y.v y.v))
        (F.mul_congr (F.eq_refl D) (F.eq_symm (F.mul_mul_mul_comm q y.v q y.v))))
      (F.eq_symm (F.mul_mul_mul_comm q y.u q y.u))
      (F.mul_lt_mul_of_pos_left hq2 hdom)
    exact Or.inr (Or.inl ⟨F.mul_pos hq hu, hvlt, hdom'⟩)
  | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
    have hult := F.lt_congr (F.eq_refl _) (F.mul_zero q) (F.mul_lt_mul_of_pos_left hq hu)
    have hdom' := F.lt_congr
      (F.eq_symm (F.mul_mul_mul_comm q y.u q y.u))
      (F.eq_trans (F.mul_left_comm (F.mul q q) D (F.mul y.v y.v))
        (F.mul_congr (F.eq_refl D) (F.eq_symm (F.mul_mul_mul_comm q y.v q y.v))))
      (F.mul_lt_mul_of_pos_left hq2 hdom)
    exact Or.inr (Or.inr ⟨hult, F.mul_pos hq hv, hdom'⟩)

theorem pos_gen_mul {d : Nat} (hnd : F.NoFieldSqrt d) {y : ExtPair F.K} (hy : Pos F d y) :
    Pos F d (mul F d (gen F) y) := by
  let D := F.ofNat d
  have hD : F.Pos D := F.ofNat_pos (F.noFieldSqrt_pos hnd)
  have heq : eq F (mul F d (gen F) y) ⟨F.mul D y.v, y.u⟩ :=
    ⟨F.eq_trans (F.add_congr (F.zero_mul y.u)
        (F.mul_congr (F.eq_refl D) (F.one_mul y.v))) (F.zero_add _),
     F.eq_trans (F.add_congr (F.zero_mul y.v) (F.one_mul y.u)) (F.zero_add _)⟩
  refine pos_congr F d (eq_symm F heq) ?_
  match hy with
  | Or.inl ⟨hu, hv, huv⟩ =>
    exact Or.inl ⟨F.mul_nonneg (Or.inl hD) hv, hu,
      match huv with
      | Or.inl hpu => Or.inr hpu
      | Or.inr hpv => Or.inl (F.mul_pos hD hpv)⟩
  | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
    have hult := F.lt_congr (F.eq_refl _) (F.mul_zero D) (F.mul_lt_mul_of_pos_left hD hv)
    have hdom' := F.lt_congr
      (F.eq_symm (F.eq_trans (F.mul_mul_mul_comm D y.v D y.v) (F.mul_assoc D D (F.mul y.v y.v))))
      (F.eq_refl _) (F.mul_lt_mul_of_pos_left hD hdom)
    exact Or.inr (Or.inr ⟨hult, hu, hdom'⟩)
  | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
    have hdom' := F.lt_congr (F.eq_refl _)
      (F.eq_symm (F.eq_trans (F.mul_mul_mul_comm D y.v D y.v) (F.mul_assoc D D (F.mul y.v y.v))))
      (F.mul_lt_mul_of_pos_left hD hdom)
    exact Or.inr (Or.inl ⟨F.mul_pos hD hv, hu, hdom'⟩)

theorem decomp_pair (d : Nat) (z : ExtPair F.K) :
    eq F z (add F (emb F z.u) (mul F d (emb F z.v) (gen F))) :=
  ⟨F.eq_symm (F.eq_trans
      (F.add_congr (F.eq_refl z.u)
        (F.eq_trans
          (F.add_congr (F.mul_zero z.v)
            (F.eq_trans (F.mul_congr (F.eq_refl (F.ofNat d)) (F.zero_mul F.one)) (F.mul_zero (F.ofNat d))))
          (F.add_zero F.zero)))
      (F.add_zero z.u)),
   F.eq_symm (F.eq_trans
      (F.add_congr (F.eq_refl F.zero)
        (F.eq_trans (F.add_congr (F.mul_one z.v) (F.zero_mul F.zero)) (F.add_zero z.v)))
      (F.zero_add z.v))⟩

theorem mul_pos_nonneg_left {d : Nat} (hnd : F.NoFieldSqrt d) {x y : ExtPair F.K}
    (hxu : F.nonneg x.u) (hxv : F.nonneg x.v) (hxuv : F.Pos x.u ∨ F.Pos x.v) (hy : Pos F d y) :
    Pos F d (mul F d x y) := by
  have heq : eq F (mul F d x y)
      (add F (mul F d (emb F x.u) y) (mul F d (emb F x.v) (mul F d (gen F) y))) :=
    eq_trans F (mul_congr F d (decomp_pair F d x) (eq_refl F y))
      (eq_trans F (add_mul F d (emb F x.u) (mul F d (emb F x.v) (gen F)) y)
        (add_congr F (eq_refl F (mul F d (emb F x.u) y)) (mul_assoc F d (emb F x.v) (gen F) y)))
  refine pos_congr F d (eq_symm F heq) ?_
  match hxu, hxv with
  | Or.inl hpu, Or.inl hpv =>
    exact pos_add F d (pos_scale F d hpu hy) (pos_scale F d hpv (pos_gen_mul F hnd hy))
  | Or.inl hpu, Or.inr hv0 =>
    have hveq : eq F (emb F x.v) (zero F) := ⟨hv0, F.eq_refl F.zero⟩
    have h0 : eq F (mul F d (emb F x.v) (mul F d (gen F) y)) (zero F) :=
      eq_trans F (mul_congr F d hveq (eq_refl F (mul F d (gen F) y))) (zero_mul F d _)
    exact pos_congr F d (eq_symm F (eq_trans F (add_congr F (eq_refl F (mul F d (emb F x.u) y)) h0) (add_zero F _)))
      (pos_scale F d hpu hy)
  | Or.inr hu0, Or.inl hpv =>
    have hueq : eq F (emb F x.u) (zero F) := ⟨hu0, F.eq_refl F.zero⟩
    have h0 : eq F (mul F d (emb F x.u) y) (zero F) :=
      eq_trans F (mul_congr F d hueq (eq_refl F y)) (zero_mul F d y)
    exact pos_congr F d (eq_symm F (eq_trans F (add_congr F h0 (eq_refl F (mul F d (emb F x.v) (mul F d (gen F) y)))) (zero_add F _)))
      (pos_scale F d hpv (pos_gen_mul F hnd hy))
  | Or.inr hu0, Or.inr hv0 =>
    match hxuv with
    | Or.inl hpu => exact False.elim (F.pos_not_zero hpu hu0)
    | Or.inr hpv => exact False.elim (F.pos_not_zero hpv hv0)

theorem mul_pos {d : Nat} (hnd : F.NoFieldSqrt d) {x y : ExtPair F.K}
    (hx : Pos F d x) (hy : Pos F d y) : Pos F d (mul F d x y) := by
  let D := F.ofNat d
  match hx with
  | Or.inl ⟨hxu, hxv, hxuv⟩ => exact mul_pos_nonneg_left F hnd hxu hxv hxuv hy
  | Or.inr (Or.inl ⟨hxu, hxv, hxdom⟩) =>
    have hnv := (F.neg_pos_iff x.v).mpr hxv
    have hxc : eq F (mul F d x (conj F x)) (emb F (norm F d x)) :=
      ⟨F.add_congr (F.eq_refl (F.mul x.u x.u))
          (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_neg x.v x.v)) (F.mul_neg D (F.mul x.v x.v))),
       F.eq_trans (F.add_congr (F.mul_neg x.u x.v) (F.mul_comm x.v x.u)) (F.neg_add_self (F.mul x.u x.v))⟩
    have hprod_pos : Pos F d (mul F d (conj F x) (mul F d x y)) := by
      have heq : eq F (mul F d (conj F x) (mul F d x y)) (mul F d (emb F (norm F d x)) y) :=
        eq_trans F (eq_symm F (mul_assoc F d (conj F x) x y))
          (mul_congr F d (eq_trans F (mul_comm F d (conj F x) x) hxc) (eq_refl F y))
      exact pos_congr F d (eq_symm F heq) (pos_scale F d ((F.lt_iff_pos_sub _ _).mp hxdom) hy)
    match pos_trichotomy F hnd (mul F d x y) with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      exact False.elim (pos_not_zero F d hprod_pos
        (eq_trans F (mul_congr F d (eq_refl F (conj F x)) h0) (mul_zero F d (conj F x))))
    | Or.inr (Or.inr hn) =>
      have hneg_pos := mul_pos_nonneg_left F hnd (x := conj F x) (Or.inl hxu) (Or.inl hnv) (Or.inl hxu) hn
      exact False.elim (pos_neg_false F d hprod_pos
        (pos_congr F d (mul_neg_right F d (conj F x) (mul F d x y)) hneg_pos))
  | Or.inr (Or.inr ⟨hxu, hxv, hxdom⟩) =>
    let w : ExtPair F.K := neg F (conj F x)
    have hnu := (F.neg_pos_iff x.u).mpr hxu
    have hwv : F.Pos w.v := F.pos_congr (F.eq_symm (F.neg_neg x.v)) hxv
    have hxw : eq F (mul F d x w) (emb F (F.sub (F.mul D (F.mul x.v x.v)) (F.mul x.u x.u))) :=
      ⟨F.eq_trans (F.add_comm _ _)
          (F.add_congr (F.mul_congr (F.eq_refl D) (F.mul_congr (F.eq_refl x.v) (F.neg_neg x.v)))
            (F.mul_neg x.u x.u)),
       F.eq_trans (F.add_congr (F.mul_congr (F.eq_refl x.u) (F.neg_neg x.v))
          (F.eq_trans (F.mul_neg x.v x.u) (F.neg_congr (F.mul_comm x.v x.u))))
         (F.add_neg_self (F.mul x.u x.v))⟩
    have hprod_pos : Pos F d (mul F d w (mul F d x y)) := by
      have heq : eq F (mul F d w (mul F d x y))
          (mul F d (emb F (F.sub (F.mul D (F.mul x.v x.v)) (F.mul x.u x.u))) y) :=
        eq_trans F (eq_symm F (mul_assoc F d w x y))
          (mul_congr F d (eq_trans F (mul_comm F d w x) hxw) (eq_refl F y))
      exact pos_congr F d (eq_symm F heq) (pos_scale F d ((F.lt_iff_pos_sub _ _).mp hxdom) hy)
    match pos_trichotomy F hnd (mul F d x y) with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      exact False.elim (pos_not_zero F d hprod_pos
        (eq_trans F (mul_congr F d (eq_refl F w) h0) (mul_zero F d w)))
    | Or.inr (Or.inr hn) =>
      have hneg_pos := mul_pos_nonneg_left F hnd (x := w) (Or.inl hnu) (Or.inl hwv) (Or.inl hnu) hn
      exact False.elim (pos_neg_false F d hprod_pos
        (pos_congr F d (mul_neg_right F d w (mul F d x y)) hneg_pos))

/-! ## Section 3: Exact Boolean decision oracle posBool / ltBool -/

def posBool (d : Nat) (x : ExtPair F.K) : Bool :=
  let D := F.ofNat d
  match F.posBool x.u with
  | true =>
    match F.ltBool x.v F.zero with
    | true => F.ltBool (F.mul D (F.mul x.v x.v)) (F.mul x.u x.u)
    | false => true
  | false =>
    match F.ltBool x.u F.zero with
    | true =>
      match F.posBool x.v with
      | true => F.ltBool (F.mul x.u x.u) (F.mul D (F.mul x.v x.v))
      | false => false
    | false => F.posBool x.v

def ltBool (d : Nat) (x y : ExtPair F.K) : Bool := posBool F d (sub F y x)

theorem posBool_true_iff (d : Nat) (x : ExtPair F.K) : posBool F d x = true ↔ Pos F d x := by
  let D := F.ofNat d
  unfold posBool
  match hu_pos : F.posBool x.u with
  | true =>
    have hpu : F.Pos x.u := (F.posBool_true_iff x.u).mp hu_pos
    match hv_neg : F.ltBool x.v F.zero with
    | true =>
      have hvlt : F.lt x.v F.zero := (F.ltBool_true_iff _ _).mp hv_neg
      constructor
      · intro hdom
        exact Or.inr (Or.inl ⟨hpu, hvlt, (F.ltBool_true_iff _ _).mp hdom⟩)
      · intro hp
        match hp with
        | Or.inl ⟨_, hvn, _⟩ => exact False.elim (F.not_le_of_lt hvlt ((F.nonneg_iff_zero_le x.v).mp hvn))
        | Or.inr (Or.inl ⟨_, _, hdom⟩) => exact (F.ltBool_true_iff _ _).mpr hdom
        | Or.inr (Or.inr ⟨hult, _, _⟩) => exact False.elim (F.lt_irrefl F.zero (F.lt_trans hpu hult))
    | false =>
      have hvn : F.nonneg x.v := (F.nonneg_iff_zero_le x.v).mpr ((F.ltBool_false_iff _ _).mp hv_neg)
      exact ⟨fun _ => Or.inl ⟨Or.inl hpu, hvn, Or.inl hpu⟩, fun _ => rfl⟩
  | false =>
    have hu_not_pos : ¬ F.Pos x.u := fun hp =>
      Bool.noConfusion (Eq.trans hu_pos.symm ((F.posBool_true_iff x.u).mpr hp))
    match hu_neg : F.ltBool x.u F.zero with
    | true =>
      have hult : F.lt x.u F.zero := (F.ltBool_true_iff _ _).mp hu_neg
      match hv_pos : F.posBool x.v with
      | true =>
        have hpv : F.Pos x.v := (F.posBool_true_iff x.v).mp hv_pos
        constructor
        · intro hdom
          exact Or.inr (Or.inr ⟨hult, hpv, (F.ltBool_true_iff _ _).mp hdom⟩)
        · intro hp
          match hp with
          | Or.inl ⟨hun, _, _⟩ => exact False.elim (F.not_le_of_lt hult ((F.nonneg_iff_zero_le x.u).mp hun))
          | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact False.elim (hu_not_pos hpu)
          | Or.inr (Or.inr ⟨_, _, hdom⟩) => exact (F.ltBool_true_iff _ _).mpr hdom
      | false =>
        have hv_not_pos : ¬ F.Pos x.v := fun hp =>
          Bool.noConfusion (Eq.trans hv_pos.symm ((F.posBool_true_iff x.v).mpr hp))
        constructor
        · intro hf; exact Bool.noConfusion hf
        · intro hp
          match hp with
          | Or.inl ⟨hun, _, _⟩ => exact False.elim (F.not_le_of_lt hult ((F.nonneg_iff_zero_le x.u).mp hun))
          | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact False.elim (hu_not_pos hpu)
          | Or.inr (Or.inr ⟨_, hpv, _⟩) => exact False.elim (hv_not_pos hpv)
    | false =>
      have hu_ge : F.le F.zero x.u := (F.ltBool_false_iff _ _).mp hu_neg
      have hu_nn : F.nonneg x.u := (F.nonneg_iff_zero_le x.u).mpr hu_ge
      constructor
      · intro hv
        have hpv : F.Pos x.v := (F.posBool_true_iff x.v).mp hv
        exact Or.inl ⟨hu_nn, Or.inl hpv, Or.inr hpv⟩
      · intro hp
        match hp with
        | Or.inl ⟨_, _, Or.inl hpu⟩ => exact False.elim (hu_not_pos hpu)
        | Or.inl ⟨_, _, Or.inr hpv⟩ => exact (F.posBool_true_iff x.v).mpr hpv
        | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact False.elim (hu_not_pos hpu)
        | Or.inr (Or.inr ⟨hult, _, _⟩) => exact False.elim (F.not_le_of_lt hult hu_ge)

theorem ltBool_true_iff (d : Nat) (x y : ExtPair F.K) : ltBool F d x y = true ↔ lt F d x y :=
  posBool_true_iff F d (sub F y x)

/-! ## Section 4: Constructive density over F and over QRat -/

theorem bisect_width_lt {d : Nat} (hnd : F.NoFieldSqrt d) (eps : F.K) (heps : F.Pos eps) :
    ∃ n : Nat, F.lt (F.ofQRat (QRat.sub (bisect d n).2 (bisect d n).1)) eps := by
  let ⟨n, hn⟩ := F.archimedean (F.ofQRat (QRat.sub (QRat.ofNat d) QRat.one)) eps heps
  refine ⟨n, ?_⟩
  have hw := (bisect_invariants (noFieldSqrt_to_qrat F hnd) n).2.2.2.2
  have hw' : F.eq
      (F.mul (F.ofQRat (QRat.sub (bisect d n).2 (bisect d n).1)) (F.ofNat (pow2 n)))
      (F.ofQRat (QRat.sub (QRat.ofNat d) QRat.one)) :=
    F.eq_trans (F.eq_symm (F.ofQRat_mul _ _))
      (F.ofQRat_congr (QRat.eq_trans (QRat.mul_comm _ _) hw))
  have h1 := F.lt_congr (F.eq_symm hw') (F.eq_refl _) hn
  exact (F.mul_lt_mul_of_pos_right_iff (F.ofNat_pos (pow2_pos n))).mp h1

theorem approx_sandwich {d : Nat} (hnd : F.NoFieldSqrt d) (v eps : F.K) (heps : F.Pos eps) :
    ∃ t : F.K, Pos F d ⟨t, F.neg v⟩ ∧ Pos F d ⟨F.sub eps t, v⟩ := by
  let D := F.ofNat d
  have hqnd := noFieldSqrt_to_qrat F hnd
  match F.pos_trichotomy v with
  | Or.inr (Or.inl hv0) =>
    refine ⟨F.half eps, ?_, ?_⟩
    · have hhp := F.half_pos heps
      exact Or.inl ⟨Or.inl hhp, Or.inr (F.eq_trans (F.neg_congr hv0) F.neg_zero), Or.inl hhp⟩
    · have hsub : F.eq (F.sub eps (F.half eps)) (F.half eps) :=
        F.eq_trans (F.sub_congr (F.eq_symm (F.half_add_half eps)) (F.eq_refl _))
          (F.add_sub_cancel (F.half eps) (F.half eps))
      have hhp := F.pos_congr (F.eq_symm hsub) (F.half_pos heps)
      exact Or.inl ⟨Or.inl hhp, Or.inr hv0, Or.inl hhp⟩
  | Or.inl hpv =>
    have hvne := F.pos_not_zero hpv
    let delta := F.mul eps (F.inv v)
    have hdelta := F.mul_pos heps (F.inv_pos hpv)
    let ⟨n, hn⟩ := bisect_width_lt F hnd delta hdelta
    let lo := F.ofQRat (bisect d n).1
    let hi_b := F.ofQRat (bisect d n).2
    have hinv := bisect_invariants hqnd n
    have hlo_pos : F.Pos lo := (F.ofQRat_pos_iff _).mpr hinv.1
    have hhi_pos : F.Pos hi_b := (F.ofQRat_pos_iff _).mpr hinv.2.1
    have hlo2 : F.lt (F.mul lo lo) D :=
      F.lt_congr (F.ofQRat_mul _ _) (F.eq_refl D) ((F.ofQRat_lt _ _).mp hinv.2.2.1)
    have hhi2 : F.lt D (F.mul hi_b hi_b) :=
      F.lt_congr (F.eq_refl D) (F.ofQRat_mul _ _) ((F.ofQRat_lt _ _).mp hinv.2.2.2.1)
    let t := F.mul v hi_b
    refine ⟨t, ?_, ?_⟩
    · have ht_pos := F.mul_pos hpv hhi_pos
      have hnv_lt := F.lt_congr (F.eq_refl _) F.neg_zero ((F.neg_lt_neg_iff F.zero v).mpr hpv)
      have hdom : F.lt (F.mul D (F.mul (F.neg v) (F.neg v))) (F.mul t t) := by
        have s := F.mul_lt_mul_of_pos_right (F.mul_pos hpv hpv) hhi2
        have eL := F.mul_congr (F.eq_refl D) (F.eq_symm (F.neg_mul_neg v v))
        have eR := F.eq_trans (F.mul_comm (F.mul hi_b hi_b) (F.mul v v))
          (F.eq_symm (F.mul_mul_mul_comm v hi_b v hi_b))
        exact F.lt_congr eL eR s
      exact Or.inr (Or.inl ⟨ht_pos, hnv_lt, hdom⟩)
    · have hsub_eq : F.eq (F.ofQRat (QRat.sub (bisect d n).2 (bisect d n).1)) (F.sub hi_b lo) :=
        F.ofQRat_sub (bisect d n).2 (bisect d n).1
      have hvw : F.lt (F.mul v (F.sub hi_b lo)) eps := by
        have s := F.mul_lt_mul_of_pos_left hpv (F.lt_congr hsub_eq (F.eq_refl delta) hn)
        have eR : F.eq (F.mul v delta) eps :=
          F.eq_trans (F.mul_left_comm v eps (F.inv v))
            (F.eq_trans (F.mul_congr (F.eq_refl eps) (F.mul_inv_cancel hvne)) (F.mul_one eps))
        exact F.lt_congr (F.eq_refl _) eR s
      have hm1 : Pos F d ⟨F.sub eps (F.mul v (F.sub hi_b lo)), F.zero⟩ := by
        have hp := (F.lt_iff_pos_sub _ _).mp hvw
        exact Or.inl ⟨Or.inl hp, Or.inr (F.eq_refl F.zero), Or.inl hp⟩
      have hm2 : Pos F d ⟨F.neg (F.mul v lo), v⟩ := by
        have hlt := F.lt_congr (F.eq_refl _) F.neg_zero ((F.neg_lt_neg_iff F.zero _).mpr (F.mul_pos hpv hlo_pos))
        have hdom : F.lt (F.mul (F.neg (F.mul v lo)) (F.neg (F.mul v lo))) (F.mul D (F.mul v v)) := by
          have s := F.mul_lt_mul_of_pos_right (F.mul_pos hpv hpv) hlo2
          have eL := F.eq_trans (F.mul_comm (F.mul lo lo) (F.mul v v))
            (F.eq_trans (F.eq_symm (F.mul_mul_mul_comm v lo v lo))
              (F.eq_symm (F.neg_mul_neg (F.mul v lo) (F.mul v lo))))
          exact F.lt_congr eL (F.eq_refl _) s
        exact Or.inr (Or.inr ⟨hlt, hpv, hdom⟩)
      have heq : eq F (add F ⟨F.sub eps (F.mul v (F.sub hi_b lo)), F.zero⟩ ⟨F.neg (F.mul v lo), v⟩)
                      ⟨F.sub eps t, v⟩ := by
        constructor
        · have s1 := F.add_assoc eps (F.neg (F.mul v (F.sub hi_b lo))) (F.neg (F.mul v lo))
          have s2 : F.eq (F.add (F.neg (F.mul v (F.sub hi_b lo))) (F.neg (F.mul v lo))) (F.neg t) :=
            F.eq_trans (F.eq_symm (F.neg_add _ _))
              (F.neg_congr (F.eq_trans (F.eq_symm (F.mul_add v (F.sub hi_b lo) lo))
                (F.mul_congr (F.eq_refl v) (F.sub_add_cancel hi_b lo))))
          exact F.eq_trans s1 (F.add_congr (F.eq_refl eps) s2)
        · exact F.zero_add v
      exact pos_congr F d heq (pos_add F d hm1 hm2)
  | Or.inr (Or.inr hnv) =>
    let nv := F.neg v
    have hvlt := (F.neg_pos_iff v).mp hnv
    have hnvne := F.pos_not_zero hnv
    let delta := F.mul eps (F.inv nv)
    have hdelta := F.mul_pos heps (F.inv_pos hnv)
    let ⟨n, hn⟩ := bisect_width_lt F hnd delta hdelta
    let lo := F.ofQRat (bisect d n).1
    let hi_b := F.ofQRat (bisect d n).2
    have hinv := bisect_invariants hqnd n
    have hlo_pos : F.Pos lo := (F.ofQRat_pos_iff _).mpr hinv.1
    have hhi_pos : F.Pos hi_b := (F.ofQRat_pos_iff _).mpr hinv.2.1
    have hlo2 : F.lt (F.mul lo lo) D :=
      F.lt_congr (F.ofQRat_mul _ _) (F.eq_refl D) ((F.ofQRat_lt _ _).mp hinv.2.2.1)
    have hhi2 : F.lt D (F.mul hi_b hi_b) :=
      F.lt_congr (F.eq_refl D) (F.ofQRat_mul _ _) ((F.ofQRat_lt _ _).mp hinv.2.2.2.1)
    let t := F.neg (F.mul nv lo)
    refine ⟨t, ?_, ?_⟩
    · have ht_lt := F.lt_congr (F.eq_refl _) F.neg_zero ((F.neg_lt_neg_iff F.zero _).mpr (F.mul_pos hnv hlo_pos))
      have hdom : F.lt (F.mul t t) (F.mul D (F.mul nv nv)) := by
        have s := F.mul_lt_mul_of_pos_right (F.mul_pos hnv hnv) hlo2
        have eL := F.eq_trans (F.mul_comm (F.mul lo lo) (F.mul nv nv))
          (F.eq_trans (F.eq_symm (F.mul_mul_mul_comm nv lo nv lo))
            (F.eq_symm (F.neg_mul_neg (F.mul nv lo) (F.mul nv lo))))
        exact F.lt_congr eL (F.eq_refl _) s
      exact Or.inr (Or.inr ⟨ht_lt, hnv, hdom⟩)
    · have hsub_eq : F.eq (F.ofQRat (QRat.sub (bisect d n).2 (bisect d n).1)) (F.sub hi_b lo) :=
        F.ofQRat_sub (bisect d n).2 (bisect d n).1
      have hvw : F.lt (F.mul nv (F.sub hi_b lo)) eps := by
        have s := F.mul_lt_mul_of_pos_left hnv (F.lt_congr hsub_eq (F.eq_refl delta) hn)
        have eR : F.eq (F.mul nv delta) eps :=
          F.eq_trans (F.mul_left_comm nv eps (F.inv nv))
            (F.eq_trans (F.mul_congr (F.eq_refl eps) (F.mul_inv_cancel hnvne)) (F.mul_one eps))
        exact F.lt_congr (F.eq_refl _) eR s
      have hm1 : Pos F d ⟨F.sub eps (F.mul nv (F.sub hi_b lo)), F.zero⟩ := by
        have hp := (F.lt_iff_pos_sub _ _).mp hvw
        exact Or.inl ⟨Or.inl hp, Or.inr (F.eq_refl F.zero), Or.inl hp⟩
      have hm2 : Pos F d ⟨F.mul nv hi_b, v⟩ := by
        have hpos := F.mul_pos hnv hhi_pos
        have hdom : F.lt (F.mul D (F.mul v v)) (F.mul (F.mul nv hi_b) (F.mul nv hi_b)) := by
          have s := F.mul_lt_mul_of_pos_right (F.mul_pos hnv hnv) hhi2
          have eL := F.mul_congr (F.eq_refl D) (F.neg_mul_neg v v)
          have eR := F.eq_trans (F.mul_comm (F.mul hi_b hi_b) (F.mul nv nv))
            (F.eq_symm (F.mul_mul_mul_comm nv hi_b nv hi_b))
          exact F.lt_congr eL eR s
        exact Or.inr (Or.inl ⟨hpos, hvlt, hdom⟩)
      have heq : eq F (add F ⟨F.sub eps (F.mul nv (F.sub hi_b lo)), F.zero⟩ ⟨F.mul nv hi_b, v⟩)
                      ⟨F.sub eps t, v⟩ := by
        constructor
        · have s1 := F.add_assoc eps (F.neg (F.mul nv (F.sub hi_b lo))) (F.mul nv hi_b)
          have s2 : F.eq (F.add (F.neg (F.mul nv (F.sub hi_b lo))) (F.mul nv hi_b)) (F.neg t) := by
            have e1 : F.eq (F.mul nv hi_b) (F.add (F.mul nv (F.sub hi_b lo)) (F.mul nv lo)) :=
              F.eq_trans (F.mul_congr (F.eq_refl nv) (F.eq_symm (F.sub_add_cancel hi_b lo)))
                (F.mul_add nv (F.sub hi_b lo) lo)
            exact F.eq_trans (F.add_congr (F.eq_refl _) e1)
              (F.eq_trans (F.eq_symm (F.add_assoc _ _ _))
                (F.eq_trans (F.add_congr (F.neg_add_self _) (F.eq_refl _))
                  (F.eq_trans (F.zero_add _) (F.eq_symm (F.neg_neg (F.mul nv lo))))))
          exact F.eq_trans s1 (F.add_congr (F.eq_refl eps) s2)
        · exact F.zero_add v
      exact pos_congr F d heq (pos_add F d hm1 hm2)

theorem pos_margin {d : Nat} (hnd : F.NoFieldSqrt d) (z : ExtPair F.K) (hz : Pos F d z) :
    ∃ eps : F.K, F.Pos eps ∧ Pos F d ⟨F.sub z.u eps, z.v⟩ := by
  let D := F.ofNat d
  have hD : F.Pos D := F.ofNat_pos (F.noFieldSqrt_pos hnd)
  match hz with
  | Or.inl ⟨_, hv, Or.inl hpu⟩ =>
    refine ⟨F.half z.u, F.half_pos hpu, ?_⟩
    have hsub : F.eq (F.sub z.u (F.half z.u)) (F.half z.u) :=
      F.eq_trans (F.sub_congr (F.eq_symm (F.half_add_half z.u)) (F.eq_refl _))
        (F.add_sub_cancel (F.half z.u) (F.half z.u))
    have hp := F.pos_congr (F.eq_symm hsub) (F.half_pos hpu)
    exact Or.inl ⟨Or.inl hp, hv, Or.inl hp⟩
  | Or.inl ⟨hu, _, Or.inr hpv⟩ =>
    refine ⟨z.v, hpv, ?_⟩
    have h1 : Pos F d ⟨F.neg z.v, z.v⟩ := by
      have hlt := F.lt_congr (F.eq_refl _) F.neg_zero ((F.neg_lt_neg_iff F.zero z.v).mpr hpv)
      have h1d : F.lt F.one D := F.lt_congr F.ofQRat_one (F.eq_refl D) (F.ofNat_lt (F.noFieldSqrt_gt_one hnd))
      have hdom : F.lt (F.mul (F.neg z.v) (F.neg z.v)) (F.mul D (F.mul z.v z.v)) :=
        F.lt_congr (F.eq_trans (F.one_mul _) (F.eq_symm (F.neg_mul_neg z.v z.v)))
          (F.eq_refl _) (F.mul_lt_mul_of_pos_right (F.mul_pos hpv hpv) h1d)
      exact Or.inr (Or.inr ⟨hlt, hpv, hdom⟩)
    have h2 := pos_add_nonneg_left F d (x := ⟨z.u, F.zero⟩) hu (Or.inr (F.eq_refl F.zero)) h1
    have heq : eq F (add F ⟨z.u, F.zero⟩ ⟨F.neg z.v, z.v⟩) ⟨F.sub z.u z.v, z.v⟩ :=
      ⟨F.eq_refl _, F.zero_add z.v⟩
    exact pos_congr F d heq h2
  | Or.inr (Or.inl ⟨hpu, hvlt, hdom⟩) =>
    let M := F.sub (F.mul z.u z.u) (F.mul D (F.mul z.v z.v))
    have hM : F.Pos M := (F.lt_iff_pos_sub _ _).mp hdom
    let twoU := F.mul (F.ofNat 2) z.u
    have h2 : F.Pos (F.ofNat 2) := F.ofNat_pos (nat_zero_lt_succ 1)
    have h2u := F.mul_pos h2 hpu
    have h2une := F.pos_not_zero h2u
    let eps := F.mul M (F.inv twoU)
    have heps := F.mul_pos hM (F.inv_pos h2u)
    refine ⟨eps, heps, ?_⟩
    have hsub_eq : F.eq (F.mul (F.sub z.u eps) twoU)
                        (F.add (F.mul z.u z.u) (F.mul D (F.mul z.v z.v))) := by
      have s1 := F.sub_mul z.u eps twoU
      have s2 := F.mul_congr (F.eq_refl z.u) (F.mul_comm (F.ofNat 2) z.u)
      have s3 := F.eq_trans (F.eq_symm (F.mul_assoc z.u z.u (F.ofNat 2)))
        (F.eq_trans (F.mul_comm _ (F.ofNat 2)) (F.two_mul (F.mul z.u z.u)))
      have s4 : F.eq (F.mul eps twoU) M :=
        F.eq_trans (F.mul_assoc M (F.inv twoU) twoU)
          (F.eq_trans (F.mul_congr (F.eq_refl M)
            (F.eq_trans (F.mul_comm (F.inv twoU) twoU) (F.mul_inv_cancel h2une))) (F.mul_one M))
      have s5 := F.eq_trans (F.add_congr (F.eq_trans s2 s3) (F.neg_congr s4))
        (F.eq_trans (F.add_congr (F.eq_refl _) (F.neg_sub (F.mul z.u z.u) (F.mul D (F.mul z.v z.v))))
          (F.eq_trans (F.add_assoc (F.mul z.u z.u) (F.mul z.u z.u)
              (F.add (F.mul D (F.mul z.v z.v)) (F.neg (F.mul z.u z.u))))
            (F.add_congr (F.eq_refl _)
              (F.eq_trans (F.add_left_comm (F.mul z.u z.u) (F.mul D (F.mul z.v z.v)) (F.neg (F.mul z.u z.u)))
                (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_neg_self _)) (F.add_zero _))))))
      exact F.eq_trans s1 s5
    have hsub_pos : F.Pos (F.sub z.u eps) := by
      have hp := F.pos_congr (F.eq_symm hsub_eq)
        (F.pos_add_nonneg (F.mul_pos hpu hpu) (F.mul_nonneg (Or.inl hD) (F.sq_nonneg z.v)))
      have hlt := F.lt_congr (F.eq_symm (F.zero_mul twoU)) (F.eq_refl _) hp
      exact (F.mul_lt_mul_of_pos_right_iff h2u).mp hlt
    have hdom' : F.lt (F.mul D (F.mul z.v z.v)) (F.mul (F.sub z.u eps) (F.sub z.u eps)) := by
      have htwoU2 := F.mul_pos h2u h2u
      let X := F.mul z.u z.u
      let Y := F.mul D (F.mul z.v z.v)
      have hR : F.eq (F.mul (F.mul (F.sub z.u eps) (F.sub z.u eps)) (F.mul twoU twoU))
                     (F.mul (F.add X Y) (F.add X Y)) :=
        F.eq_trans (F.mul_mul_mul_comm (F.sub z.u eps) (F.sub z.u eps) twoU twoU) (F.mul_congr hsub_eq hsub_eq)
      have h4XY : F.eq (F.mul Y (F.mul twoU twoU)) (F.mul (F.ofNat 4) (F.mul X Y)) := by
        have s1 := F.mul_mul_mul_comm (F.ofNat 2) z.u (F.ofNat 2) z.u
        have s2 : F.eq (F.mul (F.ofNat 2) (F.ofNat 2)) (F.ofNat 4) := F.eq_symm (F.ofNat_mul 2 2)
        exact F.eq_trans (F.mul_congr (F.eq_refl Y) (F.eq_trans s1 (F.mul_congr s2 (F.eq_refl X))))
          (F.eq_trans (F.mul_left_comm Y (F.ofNat 4) X) (F.mul_congr (F.eq_refl _) (F.mul_comm Y X)))
      have hid : F.eq (F.add (F.mul M M) (F.mul (F.ofNat 4) (F.mul X Y)))
                      (F.mul (F.add X Y) (F.add X Y)) := by
        let T := F.mul (F.ofNat 2) (F.mul X Y)
        have hM2 : F.eq (F.mul M M) (F.add (F.add (F.mul X X) (F.neg T)) (F.mul Y Y)) :=
          F.eq_trans (F.sq_add X (F.neg Y))
            (F.add_congr (F.add_congr (F.eq_refl _)
              (F.eq_trans (F.mul_congr (F.eq_refl _) (F.mul_neg X Y)) (F.mul_neg _ _)))
              (F.neg_mul_neg Y Y))
        have h4eq : F.eq (F.mul (F.ofNat 4) (F.mul X Y)) (F.add T T) :=
          F.eq_trans (F.mul_congr (F.ofNat_add 2 2) (F.eq_refl _)) (F.add_mul (F.ofNat 2) (F.ofNat 2) (F.mul X Y))
        have hsum1 : F.eq (F.add (F.add (F.add (F.mul X X) (F.neg T)) (F.mul Y Y)) (F.add T T))
                          (F.add (F.add (F.mul X X) T) (F.mul Y Y)) := by
          have t1 := F.add_assoc (F.mul X X) (F.neg T) (F.mul Y Y)
          have t2 := F.add_congr t1 (F.eq_refl (F.add T T))
          have t3 := F.add_assoc (F.mul X X) (F.add (F.neg T) (F.mul Y Y)) (F.add T T)
          have t4 := F.add_add_add_comm (F.neg T) (F.mul Y Y) T T
          have t5 := F.eq_trans t4
            (F.eq_trans (F.add_congr (F.neg_add_self T) (F.add_comm (F.mul Y Y) T))
              (F.zero_add (F.add T (F.mul Y Y))))
          exact F.eq_trans (F.eq_trans t2 t3)
            (F.eq_trans (F.add_congr (F.eq_refl (F.mul X X)) t5)
              (F.eq_symm (F.add_assoc (F.mul X X) T (F.mul Y Y))))
        exact F.eq_trans (F.add_congr hM2 h4eq) (F.eq_trans hsum1 (F.eq_symm (F.sq_add X Y)))
      have hgt : F.lt (F.mul Y (F.mul twoU twoU))
                      (F.mul (F.mul (F.sub z.u eps) (F.sub z.u eps)) (F.mul twoU twoU)) :=
        F.lt_congr (F.eq_trans (F.zero_add _) (F.eq_symm h4XY)) (F.eq_trans hid (F.eq_symm hR))
          (F.add_lt_add_right (F.mul (F.ofNat 4) (F.mul X Y)) (F.mul_pos hM hM))
      exact (F.mul_lt_mul_of_pos_right_iff htwoU2).mp hgt
    exact Or.inr (Or.inl ⟨hsub_pos, hvlt, hdom'⟩)
  | Or.inr (Or.inr ⟨hult, hpv, hdom⟩) =>
    let A := F.neg z.u
    have hA := (F.neg_pos_iff z.u).mpr hult
    have hA2 := F.lt_congr (F.eq_symm (F.neg_mul_neg z.u z.u)) (F.eq_refl _) hdom
    let M := F.sub (F.mul D (F.mul z.v z.v)) (F.mul A A)
    have hM := (F.lt_iff_pos_sub _ _).mp hA2
    let twoA := F.mul (F.ofNat 2) A
    have h2A := F.mul_pos (F.ofNat_pos (nat_zero_lt_succ 1)) hA
    let Den := F.add (F.add twoA M) F.one
    have hDen := F.pos_add (F.pos_add h2A hM) F.zero_lt_one
    have hDen_ne := F.pos_not_zero hDen
    let eps := F.mul M (F.inv Den)
    have heps := F.mul_pos hM (F.inv_pos hDen)
    refine ⟨eps, heps, ?_⟩
    have hsub_lt : F.lt (F.sub z.u eps) F.zero := by
      have heq : F.eq (F.neg (F.sub z.u eps)) (F.add A eps) :=
        F.eq_trans (F.neg_sub z.u eps) (F.add_comm eps A)
      exact (F.neg_pos_iff (F.sub z.u eps)).mp (F.pos_congr (F.eq_symm heq) (F.pos_add hA heps))
    have hM_lt_Den : F.lt M Den :=
      F.lt_trans (F.lt_congr (F.zero_add M) (F.eq_refl _) (F.add_lt_add_right M h2A))
        (F.lt_congr (F.add_zero _) (F.eq_refl _) (F.add_lt_add_left (F.add twoA M) F.zero_lt_one))
    have heps_lt_one : F.lt eps F.one :=
      F.lt_congr (F.eq_refl _) (F.mul_inv_cancel hDen_ne) (F.mul_lt_mul_of_pos_right (F.inv_pos hDen) hM_lt_Den)
    have h2A_eps_lt_Den : F.lt (F.add twoA eps) Den :=
      F.lt_trans (F.add_lt_add_left twoA heps_lt_one)
        (F.lt_congr (F.add_congr (F.add_zero twoA) (F.eq_refl _)) (F.eq_refl _)
          (F.add_lt_add_right F.one (F.add_lt_add_left twoA hM)))
    have hinc_lt_M : F.lt (F.mul eps (F.add twoA eps)) M := by
      have s := F.mul_lt_mul_of_pos_left heps h2A_eps_lt_Den
      have eR : F.eq (F.mul eps Den) M :=
        F.eq_trans (F.mul_assoc M (F.inv Den) Den)
          (F.eq_trans (F.mul_congr (F.eq_refl M)
            (F.eq_trans (F.mul_comm (F.inv Den) Den) (F.mul_inv_cancel hDen_ne))) (F.mul_one M))
      exact F.lt_congr (F.eq_refl _) eR s
    have hAeps_sq : F.lt (F.mul (F.add A eps) (F.add A eps)) (F.mul D (F.mul z.v z.v)) := by
      have h1 := F.add_lt_add_left (F.mul A A) hinc_lt_M
      have eL : F.eq (F.add (F.mul A A) (F.mul eps (F.add twoA eps))) (F.mul (F.add A eps) (F.add A eps)) := by
        have s1 := F.mul_add eps twoA eps
        have s2 : F.eq (F.mul eps twoA) (F.mul (F.ofNat 2) (F.mul A eps)) :=
          F.eq_trans (F.mul_comm eps twoA) (F.mul_assoc (F.ofNat 2) A eps)
        exact F.eq_trans (F.add_congr (F.eq_refl _) (F.eq_trans s1 (F.add_congr s2 (F.eq_refl _))))
          (F.eq_trans (F.eq_symm (F.add_assoc _ _ _)) (F.eq_symm (F.sq_add A eps)))
      have eR : F.eq (F.add (F.mul A A) M) (F.mul D (F.mul z.v z.v)) :=
        F.eq_trans (F.add_comm _ _) (F.sub_add_cancel _ _)
      exact F.lt_congr eL eR h1
    have hdom' : F.lt (F.mul (F.sub z.u eps) (F.sub z.u eps)) (F.mul D (F.mul z.v z.v)) := by
      have heq : F.eq (F.neg (F.sub z.u eps)) (F.add A eps) :=
        F.eq_trans (F.neg_sub z.u eps) (F.add_comm eps A)
      exact F.lt_congr
        (F.eq_trans (F.mul_congr (F.eq_symm heq) (F.eq_symm heq))
          (F.neg_mul_neg (F.sub z.u eps) (F.sub z.u eps)))
        (F.eq_refl _) hAeps_sq
    exact Or.inr (Or.inr ⟨hsub_lt, hpv, hdom'⟩)

theorem ext_dense_base {d : Nat} (hnd : F.NoFieldSqrt d) (x y : ExtPair F.K) (h : lt F d x y) :
    ∃ u : F.K, lt F d x (emb F u) ∧ lt F d (emb F u) y := by
  let ⟨eps, heps, hmargin⟩ := pos_margin F hnd (sub F y x) h
  let ⟨t, ht1, ht2⟩ := approx_sandwich F hnd x.v eps heps
  refine ⟨F.add x.u t, ?_, ?_⟩
  · have heq : eq F ⟨t, F.neg x.v⟩ (sub F (emb F (F.add x.u t)) x) :=
      ⟨F.eq_symm (F.eq_trans (F.add_congr (F.add_comm x.u t) (F.eq_refl _)) (F.add_sub_cancel t x.u)),
       F.eq_symm (F.zero_add (F.neg x.v))⟩
    exact pos_congr F d heq ht1
  · have hsum := pos_add F d ht2 hmargin
    have heq : eq F (add F ⟨F.sub eps t, x.v⟩ ⟨F.sub (F.sub y.u x.u) eps, F.sub y.v x.v⟩)
                    (sub F y (emb F (F.add x.u t))) := by
      constructor
      · have s1 := F.add_comm (F.sub eps t) (F.sub (F.sub y.u x.u) eps)
        have s2 := F.sub_cancel_mid (F.sub y.u x.u) eps t
        have s3 := F.eq_trans (F.add_assoc y.u (F.neg x.u) (F.neg t))
          (F.add_congr (F.eq_refl y.u) (F.eq_symm (F.neg_add x.u t)))
        exact F.eq_trans s1 (F.eq_trans s2 s3)
      · exact F.eq_trans (F.add_comm x.v (F.sub y.v x.v))
          (F.eq_trans (F.sub_add_cancel y.v x.v)
            (F.eq_symm (F.eq_trans (F.add_congr (F.eq_refl y.v) F.neg_zero) (F.add_zero y.v))))
    exact pos_congr F d heq hsum

theorem ext_dense_qrat {d : Nat} (hnd : F.NoFieldSqrt d) (x y : ExtPair F.K) (h : lt F d x y) :
    ∃ q : QRat, lt F d x (ofQRat F q) ∧ lt F d (ofQRat F q) y := by
  let ⟨u1, hx1, h1y⟩ := ext_dense_base F hnd x y h
  let ⟨u2, h12, h2y⟩ := ext_dense_base F hnd (emb F u1) y h1y
  have hu12 : F.lt u1 u2 := (emb_lt F d u1 u2).mpr h12
  let ⟨q, hq1, hq2⟩ := F.dense_qrat u1 u2 hu12
  exact ⟨q, lt_trans F d hx1 ((emb_lt F d u1 (F.ofQRat q)).mp hq1),
            lt_trans F d ((emb_lt F d (F.ofQRat q) u2).mp hq2) h2y⟩

end ExtPair

/-! ## Section 5: Packaged OrderedSetoidField extension QExt & Besicovitch lifting -/

def QExt (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d) : OrderedSetoidField where
  K := ExtPair F.K
  eq := ExtPair.eq F
  zero := ExtPair.zero F
  one := ExtPair.one F
  add := ExtPair.add F
  neg := ExtPair.neg F
  mul := ExtPair.mul F d
  inv := ExtPair.inv F d
  ofQRat := ExtPair.ofQRat F
  lt := ExtPair.lt F d
  ltBool := ExtPair.ltBool F d
  encode := ExtPair.encode F
  eq_refl := ExtPair.eq_refl F
  eq_symm := @ExtPair.eq_symm F
  eq_trans := @ExtPair.eq_trans F
  add_congr := @ExtPair.add_congr F
  neg_congr := @ExtPair.neg_congr F
  mul_congr := @ExtPair.mul_congr F d
  lt_congr := @ExtPair.lt_congr F d
  add_comm := ExtPair.add_comm F
  add_assoc := ExtPair.add_assoc F
  add_zero := ExtPair.add_zero F
  add_neg_self := ExtPair.add_neg_self F
  mul_comm := ExtPair.mul_comm F d
  mul_assoc := ExtPair.mul_assoc F d
  mul_one := ExtPair.mul_one F d
  mul_add := ExtPair.mul_add F d
  mul_inv_cancel := @ExtPair.mul_inv_cancel F d hnd
  lt_irrefl := ExtPair.lt_irrefl F d
  lt_trans := @ExtPair.lt_trans F d
  trichotomy := ExtPair.trichotomy F hnd
  add_lt_add_left := fun z _ _ h => ExtPair.add_lt_add_left F d z h
  mul_pos := fun {x y} hx hy => by
    have hx' : ExtPair.Pos F d x :=
      ExtPair.pos_congr F d ⟨F.eq_trans (F.add_congr (F.eq_refl x.u) F.neg_zero) (F.add_zero x.u),
                             F.eq_trans (F.add_congr (F.eq_refl x.v) F.neg_zero) (F.add_zero x.v)⟩ hx
    have hy' : ExtPair.Pos F d y :=
      ExtPair.pos_congr F d ⟨F.eq_trans (F.add_congr (F.eq_refl y.u) F.neg_zero) (F.add_zero y.u),
                             F.eq_trans (F.add_congr (F.eq_refl y.v) F.neg_zero) (F.add_zero y.v)⟩ hy
    have hxy := ExtPair.mul_pos F hnd hx' hy'
    exact ExtPair.pos_congr F d
      (ExtPair.eq_symm F ⟨F.eq_trans (F.add_congr (F.eq_refl _) F.neg_zero) (F.add_zero _),
                          F.eq_trans (F.add_congr (F.eq_refl _) F.neg_zero) (F.add_zero _)⟩) hxy
  zero_lt_one := (ExtPair.emb_lt F d F.zero F.one).mp F.zero_lt_one
  ltBool_true_iff := ExtPair.ltBool_true_iff F d
  ofQRat_zero := ⟨F.ofQRat_zero, F.eq_refl F.zero⟩
  ofQRat_one := ⟨F.ofQRat_one, F.eq_refl F.zero⟩
  ofQRat_add := fun p q => by
    have h1 : ExtPair.eq F (ExtPair.ofQRat F (p.add q))
        (ExtPair.emb F (F.add (F.ofQRat p) (F.ofQRat q))) :=
      ⟨F.ofQRat_add p q, F.eq_refl F.zero⟩
    exact ExtPair.eq_trans F h1 (ExtPair.emb_add F (F.ofQRat p) (F.ofQRat q))
  ofQRat_mul := fun p q => by
    have h1 : ExtPair.eq F (ExtPair.ofQRat F (p.mul q))
        (ExtPair.emb F (F.mul (F.ofQRat p) (F.ofQRat q))) :=
      ⟨F.ofQRat_mul p q, F.eq_refl F.zero⟩
    exact ExtPair.eq_trans F h1 (ExtPair.emb_mul F d (F.ofQRat p) (F.ofQRat q))
  ofQRat_lt := fun p q =>
    ⟨fun h => (ExtPair.emb_lt F d (F.ofQRat p) (F.ofQRat q)).mp ((F.ofQRat_lt p q).mp h),
     fun h => (F.ofQRat_lt p q).mpr ((ExtPair.emb_lt F d (F.ofQRat p) (F.ofQRat q)).mpr h)⟩
  dense_qrat := ExtPair.ext_dense_qrat F hnd
  encode_inj := @ExtPair.encode_inj F

/-- Besicovitch elementary lifting lemma (0 axioms):
    if a, b, and a*b are non-squares in F, then b remains a non-square in QExt F a. -/
theorem noFieldSqrt_lift (F : OrderedSetoidField) {a b : Nat}
    (hna : F.NoFieldSqrt a) (hnb : F.NoFieldSqrt b) (hnab : F.NoFieldSqrt (a * b)) :
    (QExt F a hna).NoFieldSqrt b := by
  intro x heq
  have hre : F.eq (F.add (F.mul x.u x.u) (F.mul (F.ofNat a) (F.mul x.v x.v))) (F.ofNat b) := heq.1
  have him : F.eq (F.add (F.mul x.u x.v) (F.mul x.v x.u)) F.zero := heq.2
  have h2uv : F.eq (F.mul (F.ofNat 2) (F.mul x.u x.v)) F.zero :=
    F.eq_trans (F.two_mul (F.mul x.u x.v))
      (F.eq_trans (F.add_congr (F.eq_refl _) (F.mul_comm x.u x.v)) him)
  have huv0 : F.eq (F.mul x.u x.v) F.zero :=
    match F.mul_eq_zero_iff.mp h2uv with
    | Or.inl h20 => False.elim (F.pos_not_zero (F.ofNat_pos (nat_zero_lt_succ 1)) h20)
    | Or.inr huv => huv
  match F.mul_eq_zero_iff.mp huv0 with
  | Or.inr hv0 =>
    have hu2 : F.eq (F.mul x.u x.u) (F.ofNat b) :=
      F.eq_trans (F.eq_symm (F.add_zero _))
        (F.eq_trans
          (F.add_congr (F.eq_refl _)
            (F.eq_symm (F.eq_trans (F.mul_congr (F.eq_refl _) (F.mul_congr hv0 hv0))
              (F.eq_trans (F.mul_congr (F.eq_refl _) (F.mul_zero F.zero)) (F.mul_zero _)))))
          hre)
    exact hnb x.u hu2
  | Or.inl hu0 =>
    have hav2 : F.eq (F.mul (F.ofNat a) (F.mul x.v x.v)) (F.ofNat b) :=
      F.eq_trans (F.eq_symm (F.zero_add _))
        (F.eq_trans
          (F.add_congr (F.eq_symm (F.eq_trans (F.mul_congr hu0 hu0) (F.mul_zero F.zero))) (F.eq_refl _))
          hre)
    let r := F.mul (F.ofNat a) x.v
    have hr2 : F.eq (F.mul r r) (F.ofNat (a * b)) := by
      have s1 := F.mul_mul_mul_comm (F.ofNat a) x.v (F.ofNat a) x.v
      have s2 := F.mul_assoc (F.ofNat a) (F.ofNat a) (F.mul x.v x.v)
      have s3 := F.mul_congr (F.eq_refl (F.ofNat a)) hav2
      exact F.eq_trans s1 (F.eq_trans s2 (F.eq_trans s3 (F.eq_symm (F.ofNat_mul a b))))
    exact hnab r hr2

/-! ## Section 6: Field automorphisms and sign-flip lifting (for (Z/2)^k Galois group) -/

set_option genInjectivity false in
structure FieldAuto (F : OrderedSetoidField) where
  fn : F.K → F.K
  congr : ∀ {x y : F.K}, F.eq x y → F.eq (fn x) (fn y)
  map_zero : F.eq (fn F.zero) F.zero
  map_one : F.eq (fn F.one) F.one
  map_add : ∀ x y : F.K, F.eq (fn (F.add x y)) (F.add (fn x) (fn y))
  map_neg : ∀ x : F.K, F.eq (fn (F.neg x)) (F.neg (fn x))
  map_mul : ∀ x y : F.K, F.eq (fn (F.mul x y)) (F.mul (fn x) (fn y))
  map_ofNat : ∀ n : Nat, F.eq (fn (F.ofNat n)) (F.ofNat n)

def FieldAuto.eq {F : OrderedSetoidField} (φ ψ : FieldAuto F) : Prop :=
  ∀ x : F.K, F.eq (φ.fn x) (ψ.fn x)

def idAuto (F : OrderedSetoidField) : FieldAuto F where
  fn := fun x => x
  congr := fun h => h
  map_zero := F.eq_refl F.zero
  map_one := F.eq_refl F.one
  map_add := fun x y => F.eq_refl (F.add x y)
  map_neg := fun x => F.eq_refl (F.neg x)
  map_mul := fun x y => F.eq_refl (F.mul x y)
  map_ofNat := fun n => F.eq_refl (F.ofNat n)

def compAuto {F : OrderedSetoidField} (φ ψ : FieldAuto F) : FieldAuto F where
  fn := fun x => φ.fn (ψ.fn x)
  congr := fun h => φ.congr (ψ.congr h)
  map_zero := F.eq_trans (φ.congr ψ.map_zero) φ.map_zero
  map_one := F.eq_trans (φ.congr ψ.map_one) φ.map_one
  map_add := fun x y => F.eq_trans (φ.congr (ψ.map_add x y)) (φ.map_add (ψ.fn x) (ψ.fn y))
  map_neg := fun x => F.eq_trans (φ.congr (ψ.map_neg x)) (φ.map_neg (ψ.fn x))
  map_mul := fun x y => F.eq_trans (φ.congr (ψ.map_mul x y)) (φ.map_mul (ψ.fn x) (ψ.fn y))
  map_ofNat := fun n => F.eq_trans (φ.congr (ψ.map_ofNat n)) (φ.map_ofNat n)

def applySign (F : OrderedSetoidField) (flip : Bool) (x : F.K) : F.K :=
  match flip with
  | false => x
  | true => F.neg x

theorem applySign_congr (F : OrderedSetoidField) (flip : Bool) {x y : F.K} (h : F.eq x y) :
    F.eq (applySign F flip x) (applySign F flip y) :=
  match flip with
  | false => h
  | true => F.neg_congr h

theorem applySign_zero (F : OrderedSetoidField) (flip : Bool) :
    F.eq (applySign F flip F.zero) F.zero :=
  match flip with
  | false => F.eq_refl F.zero
  | true => F.neg_zero

theorem applySign_add (F : OrderedSetoidField) (flip : Bool) (x y : F.K) :
    F.eq (applySign F flip (F.add x y)) (F.add (applySign F flip x) (applySign F flip y)) :=
  match flip with
  | false => F.eq_refl (F.add x y)
  | true => F.neg_add x y

theorem applySign_neg (F : OrderedSetoidField) (flip : Bool) (x : F.K) :
    F.eq (applySign F flip (F.neg x)) (F.neg (applySign F flip x)) :=
  match flip with
  | false => F.eq_refl (F.neg x)
  | true => F.eq_refl (F.neg (F.neg x))

theorem applySign_mul_same (F : OrderedSetoidField) (flip : Bool) (x y : F.K) :
    F.eq (F.mul (applySign F flip x) (applySign F flip y)) (F.mul x y) :=
  match flip with
  | false => F.eq_refl (F.mul x y)
  | true => F.neg_mul_neg x y

theorem applySign_mul_right (F : OrderedSetoidField) (flip : Bool) (x y : F.K) :
    F.eq (applySign F flip (F.mul x y)) (F.mul x (applySign F flip y)) :=
  match flip with
  | false => F.eq_refl (F.mul x y)
  | true => F.eq_symm (F.mul_neg x y)

theorem applySign_mul_left (F : OrderedSetoidField) (flip : Bool) (x y : F.K) :
    F.eq (applySign F flip (F.mul x y)) (F.mul (applySign F flip x) y) :=
  match flip with
  | false => F.eq_refl (F.mul x y)
  | true => F.eq_symm (F.neg_mul x y)

theorem applySign_comp (F : OrderedSetoidField) (b1 b2 : Bool) (x : F.K) :
    F.eq (applySign F b1 (applySign F b2 x)) (applySign F (xor b1 b2) x) :=
  match b1, b2 with
  | false, false => F.eq_refl x
  | false, true => F.eq_refl (F.neg x)
  | true, false => F.eq_refl (F.neg x)
  | true, true => F.neg_neg x

theorem fieldAuto_applySign {F : OrderedSetoidField} (φ : FieldAuto F) (flip : Bool) (x : F.K) :
    F.eq (φ.fn (applySign F flip x)) (applySign F flip (φ.fn x)) :=
  match flip with
  | false => F.eq_refl (φ.fn x)
  | true => φ.map_neg x

def liftAuto (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d)
    (φ : FieldAuto F) (flip : Bool) : FieldAuto (QExt F d hnd) where
  fn := fun x => ⟨φ.fn x.u, applySign F flip (φ.fn x.v)⟩
  congr := fun h => ⟨φ.congr h.1, applySign_congr F flip (φ.congr h.2)⟩
  map_zero := ⟨φ.map_zero, F.eq_trans (applySign_congr F flip φ.map_zero) (applySign_zero F flip)⟩
  map_one := ⟨φ.map_one, F.eq_trans (applySign_congr F flip φ.map_zero) (applySign_zero F flip)⟩
  map_add := fun x y =>
    ⟨φ.map_add x.u y.u,
     F.eq_trans (applySign_congr F flip (φ.map_add x.v y.v)) (applySign_add F flip (φ.fn x.v) (φ.fn y.v))⟩
  map_neg := fun x =>
    ⟨φ.map_neg x.u,
     F.eq_trans (applySign_congr F flip (φ.map_neg x.v)) (applySign_neg F flip (φ.fn x.v))⟩
  map_mul := fun x y => by
    constructor
    · have h1 := φ.map_add (F.mul x.u y.u) (F.mul (F.ofNat d) (F.mul x.v y.v))
      have h2 := φ.map_mul x.u y.u
      have h3 := F.eq_trans (φ.map_mul (F.ofNat d) (F.mul x.v y.v))
        (F.mul_congr (φ.map_ofNat d)
          (F.eq_trans (φ.map_mul x.v y.v)
            (F.eq_symm (applySign_mul_same F flip (φ.fn x.v) (φ.fn y.v)))))
      exact F.eq_trans h1 (F.add_congr h2 h3)
    · have h1 := F.eq_trans (applySign_congr F flip (φ.map_add (F.mul x.u y.v) (F.mul x.v y.u)))
        (applySign_add F flip (φ.fn (F.mul x.u y.v)) (φ.fn (F.mul x.v y.u)))
      have h2 := F.eq_trans (applySign_congr F flip (φ.map_mul x.u y.v))
        (applySign_mul_right F flip (φ.fn x.u) (φ.fn y.v))
      have h3 := F.eq_trans (applySign_congr F flip (φ.map_mul x.v y.u))
        (applySign_mul_left F flip (φ.fn x.v) (φ.fn y.u))
      exact F.eq_trans h1 (F.add_congr h2 h3)
  map_ofNat := fun n =>
    ⟨φ.map_ofNat n, F.eq_trans (applySign_congr F flip φ.map_zero) (applySign_zero F flip)⟩

theorem liftAuto_comp (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d)
    (φ ψ : FieldAuto F) (b1 b2 : Bool) :
    FieldAuto.eq (compAuto (liftAuto F d hnd φ b1) (liftAuto F d hnd ψ b2))
                 (liftAuto F d hnd (compAuto φ ψ) (xor b1 b2)) := by
  intro x
  constructor
  · exact F.eq_refl (φ.fn (ψ.fn x.u))
  · exact F.eq_trans (applySign_congr F b1 (fieldAuto_applySign φ b2 (ψ.fn x.v)))
      (applySign_comp F b1 b2 (φ.fn (ψ.fn x.v)))

theorem liftAuto_id (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d) :
    FieldAuto.eq (liftAuto F d hnd (idAuto F) false) (idAuto (QExt F d hnd)) :=
  fun x => ⟨F.eq_refl x.u, F.eq_refl x.v⟩

theorem liftAuto_gen_false (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d)
    (φ : FieldAuto F) :
    (QExt F d hnd).eq ((liftAuto F d hnd φ false).fn (ExtPair.gen F)) (ExtPair.gen F) :=
  ⟨φ.map_zero, φ.map_one⟩

theorem liftAuto_gen_true (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d)
    (φ : FieldAuto F) :
    (QExt F d hnd).eq ((liftAuto F d hnd φ true).fn (ExtPair.gen F))
                      ((QExt F d hnd).neg (ExtPair.gen F)) :=
  ⟨F.eq_trans φ.map_zero (F.eq_symm F.neg_zero), F.neg_congr φ.map_one⟩

end MultiquadraticTower
