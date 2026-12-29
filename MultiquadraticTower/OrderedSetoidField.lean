import MultiquadraticTower.QRat

/-!
  MultiquadraticTower.OrderedSetoidField —
  1. Zero-NatOps triangular Cantor pairing (pairNat) and QRat encoding.
  2. Universe-0 OrderedSetoidField interface (zero Quot, zero axioms, zero NatOps).
  3. Generic ordered-field algebra, order, halving, Archimedean property, and
     exact rational bisection proved ONCE for every F : OrderedSetoidField.
  4. Base instance QRatField : OrderedSetoidField.
-/

namespace MultiquadraticTower

/-! ## Section 1: Zero-NatOps Cantor pairing & QRat encoding -/

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_mono : ∀ {a b : Nat}, NatLe a b → NatLe (tri a) (tri b) := by
  intro a b ⟨k, hk⟩
  rw [← hk]
  clear hk
  induction k with
  | zero => exact natLe_refl (tri a)
  | succ k ih =>
    have hstep : NatLe (tri (a + k)) (tri (a + (k + 1))) := ⟨a + k + 1, rfl⟩
    exact natLe_trans ih hstep

def pairNat (a b : Nat) : Nat := tri (a + b) + b

theorem pairNat_lt_of_sum_lt {a1 b1 a2 b2 : Nat} (h : NatLt (a1 + b1) (a2 + b2)) :
    NatLt (pairNat a1 b1) (pairNat a2 b2) := by
  let ⟨k, hk⟩ := h
  have hle1 : NatLe (a1 + b1 + 1) (a2 + b2) := ⟨k, by
    rw [← hk, nat_add_assoc, nat_add_comm 1 k]⟩
  have htri : NatLe (tri (a1 + b1 + 1)) (tri (a2 + b2)) := tri_mono hle1
  have hb_lt : NatLt b1 (a1 + b1 + 1) := ⟨a1, by
    rw [nat_add_comm b1 (a1 + 1), nat_succ_add a1 b1]⟩
  have h1 : NatLt (tri (a1 + b1) + b1) (tri (a1 + b1) + (a1 + b1 + 1)) :=
    nat_add_lt_add_left (tri (a1 + b1)) hb_lt
  have h2 : NatLe (tri (a1 + b1 + 1)) (tri (a2 + b2) + b2) :=
    natLe_trans htri ⟨b2, rfl⟩
  exact natLt_of_lt_of_le h1 h2

theorem pairNat_injective {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hsum : a1 + b1 = a2 + b2 :=
    match nat_trichotomy (a1 + b1) (a2 + b2) with
    | Or.inl hlt =>
      have hbad := pairNat_lt_of_sum_lt hlt
      False.elim (natLt_irrefl (pairNat a2 b2) (h ▸ hbad))
    | Or.inr (Or.inl heq) => heq
    | Or.inr (Or.inr hgt) =>
      have hbad := pairNat_lt_of_sum_lt hgt
      False.elim (natLt_irrefl (pairNat a1 b1) (h.symm ▸ hbad))
  have hb : b1 = b2 := by
    have h' : tri (a1 + b1) + b1 = tri (a2 + b2) + b2 := h
    rw [hsum] at h'
    exact nat_add_left_cancel h'
  have ha : a1 = a2 := by
    rw [hb] at hsum
    exact nat_add_right_cancel hsum
  exact ⟨ha, hb⟩

def encodeDZ (z : DZ) : Nat := pairNat z.p z.m

theorem encodeDZ_injective {x y : DZ} (h : encodeDZ x = encodeDZ y) : x = y := by
  match x, y with
  | ⟨p1, m1⟩, ⟨p2, m2⟩ =>
    have hpair : p1 = p2 ∧ m1 = m2 := pairNat_injective h
    rw [hpair.1, hpair.2]

def encodeQRat (q : QRat) : Nat := pairNat (encodeDZ q.num) q.denPred

theorem encodeQRat_injective {x y : QRat} (h : encodeQRat x = encodeQRat y) : x = y := by
  match x, y with
  | ⟨n1, d1⟩, ⟨n2, d2⟩ =>
    have hpair : encodeDZ n1 = encodeDZ n2 ∧ d1 = d2 := pairNat_injective h
    have hn' : n1 = n2 := encodeDZ_injective hpair.1
    rw [hn', hpair.2]

/-! ## Section 2: Zero-axiom OrderedSetoidField interface (K : Type 0) -/

set_option genInjectivity false in
structure OrderedSetoidField where
  K : Type
  eq : K → K → Prop
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  ofQRat : QRat → K
  lt : K → K → Prop
  ltBool : K → K → Bool
  encode : K → Nat
  eq_refl : ∀ x : K, eq x x
  eq_symm : ∀ {x y : K}, eq x y → eq y x
  eq_trans : ∀ {x y z : K}, eq x y → eq y z → eq x z
  add_congr : ∀ {x1 x2 y1 y2 : K}, eq x1 x2 → eq y1 y2 → eq (add x1 y1) (add x2 y2)
  neg_congr : ∀ {x y : K}, eq x y → eq (neg x) (neg y)
  mul_congr : ∀ {x1 x2 y1 y2 : K}, eq x1 x2 → eq y1 y2 → eq (mul x1 y1) (mul x2 y2)
  lt_congr : ∀ {x1 x2 y1 y2 : K}, eq x1 x2 → eq y1 y2 → lt x1 y1 → lt x2 y2
  add_comm : ∀ x y : K, eq (add x y) (add y x)
  add_assoc : ∀ x y z : K, eq (add (add x y) z) (add x (add y z))
  add_zero : ∀ x : K, eq (add x zero) x
  add_neg_self : ∀ x : K, eq (add x (neg x)) zero
  mul_comm : ∀ x y : K, eq (mul x y) (mul y x)
  mul_assoc : ∀ x y z : K, eq (mul (mul x y) z) (mul x (mul y z))
  mul_one : ∀ x : K, eq (mul x one) x
  mul_add : ∀ x y z : K, eq (mul x (add y z)) (add (mul x y) (mul x z))
  mul_inv_cancel : ∀ {x : K}, ¬ eq x zero → eq (mul x (inv x)) one
  lt_irrefl : ∀ x : K, ¬ lt x x
  lt_trans : ∀ {x y z : K}, lt x y → lt y z → lt x z
  trichotomy : ∀ x y : K, lt x y ∨ eq x y ∨ lt y x
  add_lt_add_left : ∀ (z : K) {x y : K}, lt x y → lt (add z x) (add z y)
  mul_pos : ∀ {x y : K}, lt zero x → lt zero y → lt zero (mul x y)
  zero_lt_one : lt zero one
  ltBool_true_iff : ∀ x y : K, ltBool x y = true ↔ lt x y
  ofQRat_zero : eq (ofQRat QRat.zero) zero
  ofQRat_one : eq (ofQRat QRat.one) one
  ofQRat_add : ∀ p q : QRat, eq (ofQRat (QRat.add p q)) (add (ofQRat p) (ofQRat q))
  ofQRat_mul : ∀ p q : QRat, eq (ofQRat (QRat.mul p q)) (mul (ofQRat p) (ofQRat q))
  ofQRat_lt : ∀ p q : QRat, QRat.lt p q ↔ lt (ofQRat p) (ofQRat q)
  dense_qrat : ∀ x y : K, lt x y → ∃ q : QRat, lt x (ofQRat q) ∧ lt (ofQRat q) y
  encode_inj : ∀ {x y : K}, encode x = encode y → x = y

namespace OrderedSetoidField

def sub (F : OrderedSetoidField) (x y : F.K) : F.K := F.add x (F.neg y)
def ofNat (F : OrderedSetoidField) (n : Nat) : F.K := F.ofQRat (QRat.ofNat n)
def le (F : OrderedSetoidField) (x y : F.K) : Prop := F.lt x y ∨ F.eq x y
def Pos (F : OrderedSetoidField) (x : F.K) : Prop := F.lt F.zero x
def nonneg (F : OrderedSetoidField) (x : F.K) : Prop := F.lt F.zero x ∨ F.eq x F.zero
def posBool (F : OrderedSetoidField) (x : F.K) : Bool := F.ltBool F.zero x
def half (F : OrderedSetoidField) (x : F.K) : F.K := F.mul (F.ofQRat (QRat.half QRat.one)) x
def NoFieldSqrt (F : OrderedSetoidField) (d : Nat) : Prop :=
  ∀ x : F.K, ¬ F.eq (F.mul x x) (F.ofNat d)

/-! ## Section 3: Generic ring & setoid laws proved once for all F -/

theorem sub_congr (F : OrderedSetoidField) {x1 x2 y1 y2 : F.K}
    (hx : F.eq x1 x2) (hy : F.eq y1 y2) : F.eq (F.sub x1 y1) (F.sub x2 y2) :=
  F.add_congr hx (F.neg_congr hy)

theorem zero_add (F : OrderedSetoidField) (x : F.K) : F.eq (F.add F.zero x) x :=
  F.eq_trans (F.add_comm F.zero x) (F.add_zero x)

theorem neg_add_self (F : OrderedSetoidField) (x : F.K) : F.eq (F.add (F.neg x) x) F.zero :=
  F.eq_trans (F.add_comm (F.neg x) x) (F.add_neg_self x)

theorem sub_self (F : OrderedSetoidField) (x : F.K) : F.eq (F.sub x x) F.zero :=
  F.add_neg_self x

theorem add_left_comm (F : OrderedSetoidField) (a b c : F.K) :
    F.eq (F.add a (F.add b c)) (F.add b (F.add a c)) :=
  F.eq_trans (F.eq_symm (F.add_assoc a b c))
    (F.eq_trans (F.add_congr (F.add_comm a b) (F.eq_refl c)) (F.add_assoc b a c))

theorem add_add_add_comm (F : OrderedSetoidField) (a b c e : F.K) :
    F.eq (F.add (F.add a b) (F.add c e)) (F.add (F.add a c) (F.add b e)) :=
  F.eq_trans (F.add_assoc a b (F.add c e))
    (F.eq_trans (F.add_congr (F.eq_refl a) (F.add_left_comm b c e))
      (F.eq_symm (F.add_assoc a c (F.add b e))))

theorem add_right_cancel (F : OrderedSetoidField) {a b c : F.K}
    (h : F.eq (F.add a c) (F.add b c)) : F.eq a b := by
  have s1 : F.eq a (F.add (F.add a c) (F.neg c)) :=
    F.eq_symm (F.eq_trans (F.add_assoc a c (F.neg c))
      (F.eq_trans (F.add_congr (F.eq_refl a) (F.add_neg_self c)) (F.add_zero a)))
  have s2 : F.eq (F.add (F.add b c) (F.neg c)) b :=
    F.eq_trans (F.add_assoc b c (F.neg c))
      (F.eq_trans (F.add_congr (F.eq_refl b) (F.add_neg_self c)) (F.add_zero b))
  exact F.eq_trans s1 (F.eq_trans (F.add_congr h (F.eq_refl (F.neg c))) s2)

theorem neg_neg (F : OrderedSetoidField) (x : F.K) : F.eq (F.neg (F.neg x)) x :=
  F.add_right_cancel (c := F.neg x)
    (F.eq_trans (F.neg_add_self (F.neg x)) (F.eq_symm (F.add_neg_self x)))

theorem neg_zero (F : OrderedSetoidField) : F.eq (F.neg F.zero) F.zero :=
  F.eq_trans (F.eq_symm (F.zero_add (F.neg F.zero))) (F.add_neg_self F.zero)

theorem neg_add (F : OrderedSetoidField) (x y : F.K) :
    F.eq (F.neg (F.add x y)) (F.add (F.neg x) (F.neg y)) := by
  refine F.add_right_cancel (c := F.add x y) ?_
  have hL : F.eq (F.add (F.neg (F.add x y)) (F.add x y)) F.zero := F.neg_add_self (F.add x y)
  have hR : F.eq (F.add (F.add (F.neg x) (F.neg y)) (F.add x y)) F.zero :=
    F.eq_trans (F.add_add_add_comm (F.neg x) (F.neg y) x y)
      (F.eq_trans (F.add_congr (F.neg_add_self x) (F.neg_add_self y)) (F.add_zero F.zero))
  exact F.eq_trans hL (F.eq_symm hR)

theorem sub_add_cancel (F : OrderedSetoidField) (x y : F.K) : F.eq (F.add (F.sub x y) y) x :=
  F.eq_trans (F.add_assoc x (F.neg y) y)
    (F.eq_trans (F.add_congr (F.eq_refl x) (F.neg_add_self y)) (F.add_zero x))

theorem add_sub_cancel (F : OrderedSetoidField) (x y : F.K) : F.eq (F.sub (F.add x y) y) x :=
  F.eq_trans (F.add_assoc x y (F.neg y))
    (F.eq_trans (F.add_congr (F.eq_refl x) (F.add_neg_self y)) (F.add_zero x))

theorem sub_cancel_mid (F : OrderedSetoidField) (a b c : F.K) :
    F.eq (F.add (F.sub a b) (F.sub b c)) (F.sub a c) :=
  F.eq_trans (F.add_assoc a (F.neg b) (F.add b (F.neg c)))
    (F.add_congr (F.eq_refl a)
      (F.eq_trans (F.eq_symm (F.add_assoc (F.neg b) b (F.neg c)))
        (F.eq_trans (F.add_congr (F.neg_add_self b) (F.eq_refl (F.neg c)))
          (F.zero_add (F.neg c)))))

theorem neg_sub (F : OrderedSetoidField) (a b : F.K) : F.eq (F.neg (F.sub a b)) (F.sub b a) :=
  F.eq_trans (F.neg_add a (F.neg b))
    (F.eq_trans (F.add_congr (F.eq_refl (F.neg a)) (F.neg_neg b)) (F.add_comm (F.neg a) b))

theorem one_mul (F : OrderedSetoidField) (x : F.K) : F.eq (F.mul F.one x) x :=
  F.eq_trans (F.mul_comm F.one x) (F.mul_one x)

theorem add_mul (F : OrderedSetoidField) (x y z : F.K) :
    F.eq (F.mul (F.add x y) z) (F.add (F.mul x z) (F.mul y z)) :=
  F.eq_trans (F.mul_comm (F.add x y) z)
    (F.eq_trans (F.mul_add z x y) (F.add_congr (F.mul_comm z x) (F.mul_comm z y)))

theorem mul_zero (F : OrderedSetoidField) (x : F.K) : F.eq (F.mul x F.zero) F.zero := by
  refine F.add_right_cancel (c := F.mul x F.zero) ?_
  have h1 : F.eq (F.add (F.mul x F.zero) (F.mul x F.zero)) (F.mul x (F.add F.zero F.zero)) :=
    F.eq_symm (F.mul_add x F.zero F.zero)
  have h2 : F.eq (F.mul x (F.add F.zero F.zero)) (F.mul x F.zero) :=
    F.mul_congr (F.eq_refl x) (F.add_zero F.zero)
  exact F.eq_trans (F.eq_trans h1 h2) (F.eq_symm (F.zero_add (F.mul x F.zero)))

theorem zero_mul (F : OrderedSetoidField) (x : F.K) : F.eq (F.mul F.zero x) F.zero :=
  F.eq_trans (F.mul_comm F.zero x) (F.mul_zero x)

theorem mul_neg (F : OrderedSetoidField) (x y : F.K) :
    F.eq (F.mul x (F.neg y)) (F.neg (F.mul x y)) := by
  refine F.add_right_cancel (c := F.mul x y) ?_
  have h1 := F.eq_trans (F.eq_symm (F.mul_add x (F.neg y) y))
    (F.eq_trans (F.mul_congr (F.eq_refl x) (F.neg_add_self y)) (F.mul_zero x))
  exact F.eq_trans h1 (F.eq_symm (F.neg_add_self (F.mul x y)))

theorem neg_mul (F : OrderedSetoidField) (x y : F.K) :
    F.eq (F.mul (F.neg x) y) (F.neg (F.mul x y)) :=
  F.eq_trans (F.mul_comm (F.neg x) y)
    (F.eq_trans (F.mul_neg y x) (F.neg_congr (F.mul_comm y x)))

theorem neg_mul_neg (F : OrderedSetoidField) (x y : F.K) :
    F.eq (F.mul (F.neg x) (F.neg y)) (F.mul x y) :=
  F.eq_trans (F.neg_mul x (F.neg y))
    (F.eq_trans (F.neg_congr (F.mul_neg x y)) (F.neg_neg (F.mul x y)))

theorem mul_sub (F : OrderedSetoidField) (x y z : F.K) :
    F.eq (F.mul x (F.sub y z)) (F.sub (F.mul x y) (F.mul x z)) :=
  F.eq_trans (F.mul_add x y (F.neg z)) (F.add_congr (F.eq_refl (F.mul x y)) (F.mul_neg x z))

theorem sub_mul (F : OrderedSetoidField) (x y z : F.K) :
    F.eq (F.mul (F.sub x y) z) (F.sub (F.mul x z) (F.mul y z)) :=
  F.eq_trans (F.add_mul x (F.neg y) z) (F.add_congr (F.eq_refl (F.mul x z)) (F.neg_mul y z))

theorem mul_left_comm (F : OrderedSetoidField) (a b c : F.K) :
    F.eq (F.mul a (F.mul b c)) (F.mul b (F.mul a c)) :=
  F.eq_trans (F.eq_symm (F.mul_assoc a b c))
    (F.eq_trans (F.mul_congr (F.mul_comm a b) (F.eq_refl c)) (F.mul_assoc b a c))

theorem mul_right_comm (F : OrderedSetoidField) (a b c : F.K) :
    F.eq (F.mul (F.mul a b) c) (F.mul (F.mul a c) b) :=
  F.eq_trans (F.mul_assoc a b c)
    (F.eq_trans (F.mul_congr (F.eq_refl a) (F.mul_comm b c)) (F.eq_symm (F.mul_assoc a c b)))

theorem mul_mul_mul_comm (F : OrderedSetoidField) (a b c e : F.K) :
    F.eq (F.mul (F.mul a b) (F.mul c e)) (F.mul (F.mul a c) (F.mul b e)) :=
  F.eq_trans (F.mul_assoc a b (F.mul c e))
    (F.eq_trans (F.mul_congr (F.eq_refl a) (F.mul_left_comm b c e))
      (F.eq_symm (F.mul_assoc a c (F.mul b e))))

/-! ## Section 4: Generic order, embedding, halving, and Archimedean laws -/

theorem le_congr (F : OrderedSetoidField) {x1 x2 y1 y2 : F.K}
    (hx : F.eq x1 x2) (hy : F.eq y1 y2) (h : F.le x1 y1) : F.le x2 y2 :=
  match h with
  | Or.inl hlt => Or.inl (F.lt_congr hx hy hlt)
  | Or.inr heq => Or.inr (F.eq_trans (F.eq_symm hx) (F.eq_trans heq hy))

theorem pos_congr (F : OrderedSetoidField) {x y : F.K} (h : F.eq x y) (hx : F.Pos x) : F.Pos y :=
  F.lt_congr (F.eq_refl F.zero) h hx

theorem nonneg_congr (F : OrderedSetoidField) {x y : F.K}
    (h : F.eq x y) (hx : F.nonneg x) : F.nonneg y :=
  match hx with
  | Or.inl hp => Or.inl (F.pos_congr h hp)
  | Or.inr h0 => Or.inr (F.eq_trans (F.eq_symm h) h0)

theorem pos_not_zero (F : OrderedSetoidField) {x : F.K} (hx : F.Pos x) : ¬ F.eq x F.zero :=
  fun h0 => F.lt_irrefl F.zero (F.lt_congr (F.eq_refl F.zero) h0 hx)

theorem le_refl (F : OrderedSetoidField) (x : F.K) : F.le x x := Or.inr (F.eq_refl x)

theorem le_of_lt (F : OrderedSetoidField) {x y : F.K} (h : F.lt x y) : F.le x y := Or.inl h

theorem le_of_eq (F : OrderedSetoidField) {x y : F.K} (h : F.eq x y) : F.le x y := Or.inr h

theorem not_le_of_lt (F : OrderedSetoidField) {x y : F.K} (h : F.lt x y) : ¬ F.le y x := by
  intro hle
  match hle with
  | Or.inl hyx => exact F.lt_irrefl x (F.lt_trans h hyx)
  | Or.inr heq => exact F.lt_irrefl y (F.lt_congr (F.eq_symm heq) (F.eq_refl y) h)

theorem lt_of_lt_of_le (F : OrderedSetoidField) {x y z : F.K}
    (h1 : F.lt x y) (h2 : F.le y z) : F.lt x z :=
  match h2 with
  | Or.inl hlt => F.lt_trans h1 hlt
  | Or.inr heq => F.lt_congr (F.eq_refl x) heq h1

theorem lt_of_le_of_lt (F : OrderedSetoidField) {x y z : F.K}
    (h1 : F.le x y) (h2 : F.lt y z) : F.lt x z :=
  match h1 with
  | Or.inl hlt => F.lt_trans hlt h2
  | Or.inr heq => F.lt_congr (F.eq_symm heq) (F.eq_refl z) h2

theorem le_trans (F : OrderedSetoidField) {x y z : F.K}
    (h1 : F.le x y) (h2 : F.le y z) : F.le x z :=
  match h1 with
  | Or.inl hlt => Or.inl (F.lt_of_lt_of_le hlt h2)
  | Or.inr heq => F.le_congr (F.eq_symm heq) (F.eq_refl z) h2

theorem nonneg_iff_zero_le (F : OrderedSetoidField) (x : F.K) : F.nonneg x ↔ F.le F.zero x :=
  ⟨fun h => match h with | Or.inl hp => Or.inl hp | Or.inr h0 => Or.inr (F.eq_symm h0),
   fun h => match h with | Or.inl hp => Or.inl hp | Or.inr h0 => Or.inr (F.eq_symm h0)⟩

theorem add_lt_add_right (F : OrderedSetoidField) (z : F.K) {x y : F.K}
    (h : F.lt x y) : F.lt (F.add x z) (F.add y z) :=
  F.lt_congr (F.add_comm z x) (F.add_comm z y) (F.add_lt_add_left z h)

theorem add_le_add_left (F : OrderedSetoidField) (z : F.K) {x y : F.K}
    (h : F.le x y) : F.le (F.add z x) (F.add z y) :=
  match h with
  | Or.inl hlt => Or.inl (F.add_lt_add_left z hlt)
  | Or.inr heq => Or.inr (F.add_congr (F.eq_refl z) heq)

theorem add_le_add_right (F : OrderedSetoidField) (z : F.K) {x y : F.K}
    (h : F.le x y) : F.le (F.add x z) (F.add y z) :=
  F.le_congr (F.add_comm z x) (F.add_comm z y) (F.add_le_add_left z h)

theorem lt_iff_pos_sub (F : OrderedSetoidField) (x y : F.K) : F.lt x y ↔ F.Pos (F.sub y x) := by
  constructor
  · intro h
    have h1 := F.add_lt_add_right (F.neg x) h
    exact F.lt_congr (F.add_neg_self x) (F.eq_refl (F.sub y x)) h1
  · intro h
    have h1 := F.add_lt_add_right x h
    exact F.lt_congr (F.zero_add x) (F.sub_add_cancel y x) h1

theorem neg_pos_iff (F : OrderedSetoidField) (x : F.K) : F.Pos (F.neg x) ↔ F.lt x F.zero := by
  have heq : F.eq (F.sub F.zero x) (F.neg x) := F.zero_add (F.neg x)
  exact ⟨fun h => (F.lt_iff_pos_sub x F.zero).mpr (F.pos_congr (F.eq_symm heq) h),
         fun h => F.pos_congr heq ((F.lt_iff_pos_sub x F.zero).mp h)⟩

theorem neg_lt_neg_iff (F : OrderedSetoidField) (x y : F.K) :
    F.lt (F.neg y) (F.neg x) ↔ F.lt x y := by
  have heq : F.eq (F.sub (F.neg x) (F.neg y)) (F.sub y x) :=
    F.eq_trans (F.add_congr (F.eq_refl (F.neg x)) (F.neg_neg y)) (F.add_comm (F.neg x) y)
  exact ⟨fun h => (F.lt_iff_pos_sub x y).mpr (F.pos_congr heq ((F.lt_iff_pos_sub _ _).mp h)),
         fun h => (F.lt_iff_pos_sub _ _).mpr (F.pos_congr (F.eq_symm heq) ((F.lt_iff_pos_sub x y).mp h))⟩

theorem pos_trichotomy (F : OrderedSetoidField) (x : F.K) :
    F.Pos x ∨ F.eq x F.zero ∨ F.Pos (F.neg x) :=
  match F.trichotomy F.zero x with
  | Or.inl h => Or.inl h
  | Or.inr (Or.inl h) => Or.inr (Or.inl (F.eq_symm h))
  | Or.inr (Or.inr h) => Or.inr (Or.inr ((F.neg_pos_iff x).mpr h))

theorem pos_add (F : OrderedSetoidField) {x y : F.K} (hx : F.Pos x) (hy : F.Pos y) :
    F.Pos (F.add x y) :=
  F.lt_trans hx (F.lt_congr (F.add_zero x) (F.eq_refl (F.add x y)) (F.add_lt_add_left x hy))

theorem pos_add_nonneg (F : OrderedSetoidField) {x y : F.K} (hx : F.Pos x) (hy : F.nonneg y) :
    F.Pos (F.add x y) :=
  match hy with
  | Or.inl hyp => F.pos_add hx hyp
  | Or.inr hy0 => F.pos_congr (F.eq_symm (F.eq_trans (F.add_congr (F.eq_refl x) hy0) (F.add_zero x))) hx

theorem nonneg_add (F : OrderedSetoidField) {x y : F.K} (hx : F.nonneg x) (hy : F.nonneg y) :
    F.nonneg (F.add x y) :=
  match hx with
  | Or.inl hxp => Or.inl (F.pos_add_nonneg hxp hy)
  | Or.inr hx0 => F.nonneg_congr (F.eq_symm (F.eq_trans (F.add_congr hx0 (F.eq_refl y)) (F.zero_add y))) hy

theorem mul_nonneg (F : OrderedSetoidField) {x y : F.K} (hx : F.nonneg x) (hy : F.nonneg y) :
    F.nonneg (F.mul x y) :=
  match hx with
  | Or.inr hx0 => Or.inr (F.eq_trans (F.mul_congr hx0 (F.eq_refl y)) (F.zero_mul y))
  | Or.inl hxp =>
    match hy with
    | Or.inl hyp => Or.inl (F.mul_pos hxp hyp)
    | Or.inr hy0 => Or.inr (F.eq_trans (F.mul_congr (F.eq_refl x) hy0) (F.mul_zero x))

theorem mul_eq_zero_iff (F : OrderedSetoidField) {x y : F.K} :
    F.eq (F.mul x y) F.zero ↔ F.eq x F.zero ∨ F.eq y F.zero := by
  constructor
  · intro h
    match F.pos_trichotomy x with
    | Or.inr (Or.inl hx0) => exact Or.inl hx0
    | Or.inl hxp =>
      match F.pos_trichotomy y with
      | Or.inr (Or.inl hy0) => exact Or.inr hy0
      | Or.inl hyp => exact False.elim (F.pos_not_zero (F.mul_pos hxp hyp) h)
      | Or.inr (Or.inr hyn) =>
        exact False.elim (F.pos_not_zero (F.mul_pos hxp hyn)
          (F.eq_trans (F.mul_neg x y) (F.eq_trans (F.neg_congr h) F.neg_zero)))
    | Or.inr (Or.inr hxn) =>
      match F.pos_trichotomy y with
      | Or.inr (Or.inl hy0) => exact Or.inr hy0
      | Or.inl hyp =>
        exact False.elim (F.pos_not_zero (F.mul_pos hxn hyp)
          (F.eq_trans (F.neg_mul x y) (F.eq_trans (F.neg_congr h) F.neg_zero)))
      | Or.inr (Or.inr hyn) =>
        exact False.elim (F.pos_not_zero (F.mul_pos hxn hyn) (F.eq_trans (F.neg_mul_neg x y) h))
  · intro h
    match h with
    | Or.inl hx0 => exact F.eq_trans (F.mul_congr hx0 (F.eq_refl y)) (F.zero_mul y)
    | Or.inr hy0 => exact F.eq_trans (F.mul_congr (F.eq_refl x) hy0) (F.mul_zero x)

theorem inv_pos (F : OrderedSetoidField) {x : F.K} (hx : F.Pos x) : F.Pos (F.inv x) := by
  have hxne : ¬ F.eq x F.zero := F.pos_not_zero hx
  have hmul : F.eq (F.mul x (F.inv x)) F.one := F.mul_inv_cancel hxne
  match F.pos_trichotomy (F.inv x) with
  | Or.inl hp => exact hp
  | Or.inr (Or.inl h0) =>
    have h10 : F.eq F.one F.zero :=
      F.eq_trans (F.eq_symm hmul) (F.eq_trans (F.mul_congr (F.eq_refl x) h0) (F.mul_zero x))
    exact False.elim (F.pos_not_zero F.zero_lt_one h10)
  | Or.inr (Or.inr hn) =>
    have hneg1 : F.Pos (F.neg F.one) :=
      F.pos_congr (F.eq_trans (F.mul_neg x (F.inv x)) (F.neg_congr hmul)) (F.mul_pos hx hn)
    exact False.elim (F.lt_irrefl F.zero (F.lt_trans F.zero_lt_one ((F.neg_pos_iff F.one).mp hneg1)))

theorem mul_lt_mul_of_pos_right (F : OrderedSetoidField) {x y z : F.K}
    (hz : F.Pos z) (h : F.lt x y) : F.lt (F.mul x z) (F.mul y z) :=
  (F.lt_iff_pos_sub _ _).mpr (F.pos_congr (F.sub_mul y x z) (F.mul_pos ((F.lt_iff_pos_sub x y).mp h) hz))

theorem mul_lt_mul_of_pos_left (F : OrderedSetoidField) {x y z : F.K}
    (hz : F.Pos z) (h : F.lt x y) : F.lt (F.mul z x) (F.mul z y) :=
  F.lt_congr (F.mul_comm x z) (F.mul_comm y z) (F.mul_lt_mul_of_pos_right hz h)

theorem mul_lt_mul_of_pos_right_iff (F : OrderedSetoidField) {x y z : F.K}
    (hz : F.Pos z) : F.lt (F.mul x z) (F.mul y z) ↔ F.lt x y := by
  constructor
  · intro h
    match F.trichotomy x y with
    | Or.inl hlt => exact hlt
    | Or.inr (Or.inl heq) =>
      exact False.elim (F.lt_irrefl (F.mul y z) (F.lt_congr (F.mul_congr heq (F.eq_refl z)) (F.eq_refl _) h))
    | Or.inr (Or.inr hgt) =>
      exact False.elim (F.lt_irrefl (F.mul x z) (F.lt_trans h (F.mul_lt_mul_of_pos_right hz hgt)))
  · exact F.mul_lt_mul_of_pos_right hz

theorem mul_le_mul_of_nonneg_right (F : OrderedSetoidField) {x y z : F.K}
    (hz : F.nonneg z) (h : F.le x y) : F.le (F.mul x z) (F.mul y z) :=
  match hz with
  | Or.inr hz0 =>
    Or.inr (F.eq_trans (F.mul_congr (F.eq_refl x) hz0)
      (F.eq_trans (F.mul_zero x) (F.eq_symm (F.eq_trans (F.mul_congr (F.eq_refl y) hz0) (F.mul_zero y)))))
  | Or.inl hzp =>
    match h with
    | Or.inl hlt => Or.inl (F.mul_lt_mul_of_pos_right hzp hlt)
    | Or.inr heq => Or.inr (F.mul_congr heq (F.eq_refl z))

theorem sq_nonneg (F : OrderedSetoidField) (x : F.K) : F.nonneg (F.mul x x) :=
  match F.pos_trichotomy x with
  | Or.inl hp => Or.inl (F.mul_pos hp hp)
  | Or.inr (Or.inl h0) => Or.inr (F.eq_trans (F.mul_congr h0 h0) (F.mul_zero F.zero))
  | Or.inr (Or.inr hn) => Or.inl (F.pos_congr (F.neg_mul_neg x x) (F.mul_pos hn hn))

theorem sq_lt_sq_of_nonneg (F : OrderedSetoidField) {x y : F.K}
    (hx : F.nonneg x) (h : F.lt x y) : F.lt (F.mul x x) (F.mul y y) := by
  have hy : F.Pos y := F.lt_of_le_of_lt ((F.nonneg_iff_zero_le x).mp hx) h
  have h1 : F.le (F.mul x x) (F.mul x y) :=
    F.le_congr (F.mul_comm x x) (F.mul_comm y x) (F.mul_le_mul_of_nonneg_right hx (Or.inl h))
  exact F.lt_of_le_of_lt h1 (F.mul_lt_mul_of_pos_right hy h)

theorem sq_le_sq_of_nonneg (F : OrderedSetoidField) {x y : F.K}
    (hx : F.nonneg x) (h : F.le x y) : F.le (F.mul x x) (F.mul y y) :=
  match h with
  | Or.inl hlt => Or.inl (F.sq_lt_sq_of_nonneg hx hlt)
  | Or.inr heq => Or.inr (F.mul_congr heq heq)

theorem lt_of_sq_lt_sq (F : OrderedSetoidField) {x y : F.K}
    (hy : F.nonneg y) (h : F.lt (F.mul x x) (F.mul y y)) : F.lt x y :=
  match F.trichotomy x y with
  | Or.inl hlt => hlt
  | Or.inr (Or.inl heq) =>
    False.elim (F.lt_irrefl (F.mul x x) (F.lt_congr (F.eq_refl _) (F.mul_congr (F.eq_symm heq) (F.eq_symm heq)) h))
  | Or.inr (Or.inr hgt) =>
    False.elim (F.not_le_of_lt h (Or.inl (F.sq_lt_sq_of_nonneg hy hgt)))

theorem le_of_sq_le (F : OrderedSetoidField) {x y : F.K}
    (hy : F.nonneg y) (h : F.le (F.mul x x) (F.mul y y)) : F.le x y :=
  match F.trichotomy x y with
  | Or.inl hlt => Or.inl hlt
  | Or.inr (Or.inl heq) => Or.inr heq
  | Or.inr (Or.inr hgt) =>
    False.elim (F.not_le_of_lt (F.sq_lt_sq_of_nonneg hy hgt) h)

theorem ltBool_false_iff (F : OrderedSetoidField) (x y : F.K) :
    F.ltBool x y = false ↔ F.le y x := by
  constructor
  · intro h
    match F.trichotomy x y with
    | Or.inl hlt =>
      have ht := (F.ltBool_true_iff x y).mpr hlt
      rw [h] at ht
      exact Bool.noConfusion ht
    | Or.inr (Or.inl heq) => exact Or.inr (F.eq_symm heq)
    | Or.inr (Or.inr hgt) => exact Or.inl hgt
  · intro hle
    match h : F.ltBool x y with
    | false => rfl
    | true => exact False.elim (F.not_le_of_lt ((F.ltBool_true_iff x y).mp h) hle)

theorem posBool_true_iff (F : OrderedSetoidField) (x : F.K) : F.posBool x = true ↔ F.Pos x :=
  F.ltBool_true_iff F.zero x

theorem ofQRat_congr (F : OrderedSetoidField) {p q : QRat} (h : QRat.eq p q) :
    F.eq (F.ofQRat p) (F.ofQRat q) :=
  match F.trichotomy (F.ofQRat p) (F.ofQRat q) with
  | Or.inr (Or.inl heq) => heq
  | Or.inl hlt =>
    False.elim (QRat.lt_irrefl q (QRat.lt_congr h (QRat.eq_refl q) ((F.ofQRat_lt p q).mpr hlt)))
  | Or.inr (Or.inr hgt) =>
    False.elim (QRat.lt_irrefl p (QRat.lt_congr (QRat.eq_symm h) (QRat.eq_refl p) ((F.ofQRat_lt q p).mpr hgt)))

theorem ofQRat_neg (F : OrderedSetoidField) (p : QRat) :
    F.eq (F.ofQRat (QRat.neg p)) (F.neg (F.ofQRat p)) := by
  refine F.add_right_cancel (c := F.ofQRat p) ?_
  have h1 := F.eq_trans (F.eq_symm (F.ofQRat_add (QRat.neg p) p))
    (F.eq_trans (F.ofQRat_congr (QRat.neg_add_self p)) F.ofQRat_zero)
  exact F.eq_trans h1 (F.eq_symm (F.neg_add_self (F.ofQRat p)))

theorem ofQRat_sub (F : OrderedSetoidField) (p q : QRat) :
    F.eq (F.ofQRat (QRat.sub p q)) (F.sub (F.ofQRat p) (F.ofQRat q)) :=
  F.eq_trans (F.ofQRat_add p (QRat.neg q)) (F.add_congr (F.eq_refl _) (F.ofQRat_neg q))

theorem ofQRat_pos_iff (F : OrderedSetoidField) (q : QRat) : F.Pos (F.ofQRat q) ↔ QRat.pos q :=
  ⟨fun h => (QRat.pos_iff_zero_lt q).mpr ((F.ofQRat_lt QRat.zero q).mpr (F.lt_congr (F.eq_symm F.ofQRat_zero) (F.eq_refl _) h)),
   fun h => F.lt_congr F.ofQRat_zero (F.eq_refl _) ((F.ofQRat_lt QRat.zero q).mp ((QRat.pos_iff_zero_lt q).mp h))⟩

theorem ofNat_add (F : OrderedSetoidField) (a b : Nat) :
    F.eq (F.ofNat (a + b)) (F.add (F.ofNat a) (F.ofNat b)) :=
  F.eq_trans (F.ofQRat_congr (QRat.ofNat_add a b)) (F.ofQRat_add (QRat.ofNat a) (QRat.ofNat b))

theorem ofNat_mul (F : OrderedSetoidField) (a b : Nat) :
    F.eq (F.ofNat (a * b)) (F.mul (F.ofNat a) (F.ofNat b)) :=
  F.eq_trans (F.ofQRat_congr (QRat.ofNat_mul a b)) (F.ofQRat_mul (QRat.ofNat a) (QRat.ofNat b))

theorem ofNat_pos (F : OrderedSetoidField) {n : Nat} (hn : NatLt 0 n) : F.Pos (F.ofNat n) :=
  (F.ofQRat_pos_iff (QRat.ofNat n)).mpr ((QRat.ofNat_pos_iff n).mpr hn)

theorem ofNat_nonneg (F : OrderedSetoidField) (n : Nat) : F.nonneg (F.ofNat n) :=
  match n with
  | 0 => Or.inr F.ofQRat_zero
  | k + 1 => Or.inl (F.ofNat_pos (nat_zero_lt_succ k))

theorem ofNat_lt (F : OrderedSetoidField) {a b : Nat} (h : NatLt a b) :
    F.lt (F.ofNat a) (F.ofNat b) :=
  (F.ofQRat_lt (QRat.ofNat a) (QRat.ofNat b)).mp ((QRat.ofNat_lt_iff a b).mpr h)

theorem two_mul (F : OrderedSetoidField) (a : F.K) : F.eq (F.mul (F.ofNat 2) a) (F.add a a) :=
  F.eq_trans (F.mul_congr (F.eq_trans (F.ofNat_add 1 1) (F.add_congr F.ofQRat_one F.ofQRat_one)) (F.eq_refl a))
    (F.eq_trans (F.add_mul F.one F.one a) (F.add_congr (F.one_mul a) (F.one_mul a)))

theorem sq_add (F : OrderedSetoidField) (a b : F.K) :
    F.eq (F.mul (F.add a b) (F.add a b))
         (F.add (F.add (F.mul a a) (F.mul (F.ofNat 2) (F.mul a b))) (F.mul b b)) := by
  have s1 := F.add_mul a b (F.add a b)
  have s2 := F.add_congr (F.mul_add a a b) (F.mul_add b a b)
  have s3 := F.eq_trans (F.eq_trans s1 s2)
    (F.add_assoc (F.mul a a) (F.mul a b) (F.add (F.mul b a) (F.mul b b)))
  have s4 := F.eq_trans s3
    (F.add_congr (F.eq_refl (F.mul a a))
      (F.eq_trans (F.eq_symm (F.add_assoc (F.mul a b) (F.mul b a) (F.mul b b)))
        (F.add_congr
          (F.eq_trans (F.add_congr (F.eq_refl (F.mul a b)) (F.mul_comm b a))
            (F.eq_symm (F.two_mul (F.mul a b))))
          (F.eq_refl (F.mul b b)))))
  exact F.eq_trans s4 (F.eq_symm (F.add_assoc (F.mul a a) (F.mul (F.ofNat 2) (F.mul a b)) (F.mul b b)))

theorem half_add_half (F : OrderedSetoidField) (x : F.K) : F.eq (F.add (F.half x) (F.half x)) x :=
  F.eq_trans (F.eq_symm (F.add_mul (F.ofQRat (QRat.half QRat.one)) (F.ofQRat (QRat.half QRat.one)) x))
    (F.eq_trans (F.mul_congr
      (F.eq_trans (F.eq_symm (F.ofQRat_add _ _))
        (F.eq_trans (F.ofQRat_congr (QRat.half_add_half QRat.one)) F.ofQRat_one))
      (F.eq_refl x)) (F.one_mul x))

theorem half_pos (F : OrderedSetoidField) {x : F.K} (hx : F.Pos x) : F.Pos (F.half x) :=
  F.mul_pos ((F.ofQRat_pos_iff _).mpr (QRat.half_pos (x := QRat.one) (nat_zero_lt_succ 0))) hx

theorem archimedean (F : OrderedSetoidField) (target delta : F.K) (hdelta : F.Pos delta) :
    ∃ n : Nat, F.lt target (F.mul delta (F.ofNat (pow2 n))) := by
  let ⟨q_lo, hq_lo_pos_k, hq_lo_lt⟩ := F.dense_qrat F.zero delta hdelta
  have hq_lo_pos : QRat.pos q_lo := (F.ofQRat_pos_iff q_lo).mp hq_lo_pos_k
  have h_t_lt : F.lt target (F.add target F.one) :=
    F.lt_congr (F.add_zero target) (F.eq_refl _) (F.add_lt_add_left target F.zero_lt_one)
  let ⟨q_hi, h_t_lt_hi, _⟩ := F.dense_qrat target (F.add target F.one) h_t_lt
  let ⟨n, hn⟩ := QRat.archimedean q_hi q_lo hq_lo_pos
  refine ⟨n, ?_⟩
  have h1 : F.lt (F.ofQRat q_hi) (F.mul (F.ofQRat q_lo) (F.ofNat (pow2 n))) :=
    F.lt_congr (F.eq_refl _) (F.ofQRat_mul q_lo (QRat.ofNat (pow2 n))) ((F.ofQRat_lt _ _).mp hn)
  have h2 : F.lt (F.mul (F.ofQRat q_lo) (F.ofNat (pow2 n))) (F.mul delta (F.ofNat (pow2 n))) :=
    F.mul_lt_mul_of_pos_right (F.ofNat_pos (pow2_pos n)) hq_lo_lt
  exact F.lt_trans h_t_lt_hi (F.lt_trans h1 h2)

theorem noFieldSqrt_gt_one (F : OrderedSetoidField) {d : Nat} (hd : F.NoFieldSqrt d) : NatLt 1 d := by
  match d with
  | 0 =>
    exact False.elim (hd F.zero (F.eq_trans (F.mul_zero F.zero) (F.eq_symm F.ofQRat_zero)))
  | 1 =>
    exact False.elim (hd F.one (F.eq_trans (F.mul_one F.one) (F.eq_symm F.ofQRat_one)))
  | k + 2 =>
    exact ⟨k, by rw [nat_succ_add, nat_zero_add, nat_add_comm]⟩

theorem noFieldSqrt_pos (F : OrderedSetoidField) {d : Nat} (hd : F.NoFieldSqrt d) : NatLt 0 d :=
  natLt_trans (nat_zero_lt_succ 0) (F.noFieldSqrt_gt_one hd)

end OrderedSetoidField

/-! ## Section 5: Base instance QRatField and exact rational bisection -/

def QRatField : OrderedSetoidField where
  K := QRat
  eq := QRat.eq
  zero := QRat.zero
  one := QRat.one
  add := QRat.add
  neg := QRat.neg
  mul := QRat.mul
  inv := QRat.inv
  ofQRat := fun q => q
  lt := QRat.lt
  ltBool := QRat.ltBool
  encode := encodeQRat
  eq_refl := QRat.eq_refl
  eq_symm := @QRat.eq_symm
  eq_trans := @QRat.eq_trans
  add_congr := @QRat.add_congr
  neg_congr := @QRat.neg_congr
  mul_congr := @QRat.mul_congr
  lt_congr := @QRat.lt_congr
  add_comm := QRat.add_comm
  add_assoc := QRat.add_assoc
  add_zero := QRat.add_zero
  add_neg_self := QRat.add_neg_self
  mul_comm := QRat.mul_comm
  mul_assoc := QRat.mul_assoc
  mul_one := QRat.mul_one
  mul_add := QRat.mul_add
  mul_inv_cancel := @QRat.mul_inv_cancel
  lt_irrefl := QRat.lt_irrefl
  lt_trans := @QRat.lt_trans
  trichotomy := QRat.trichotomy
  add_lt_add_left := fun z _ _ h => QRat.add_lt_add_left z h
  mul_pos := fun hx hy => (QRat.pos_iff_zero_lt _).mp
    (QRat.mul_pos ((QRat.pos_iff_zero_lt _).mpr hx) ((QRat.pos_iff_zero_lt _).mpr hy))
  zero_lt_one := (QRat.pos_iff_zero_lt QRat.one).mp (nat_zero_lt_succ 0)
  ltBool_true_iff := QRat.ltBool_true_iff
  ofQRat_zero := QRat.eq_refl QRat.zero
  ofQRat_one := QRat.eq_refl QRat.one
  ofQRat_add := fun p q => QRat.eq_refl (QRat.add p q)
  ofQRat_mul := fun p q => QRat.eq_refl (QRat.mul p q)
  ofQRat_lt := fun _ _ => ⟨fun h => h, fun h => h⟩
  dense_qrat := fun _ _ h => QRat.qrat_dense h
  encode_inj := @encodeQRat_injective

def NoRatSqrt (d : Nat) : Prop :=
  ∀ p q : Nat, NatLt 0 q → p * p ≠ d * (q * q)

theorem noRatSqrt_qrat {d : Nat} (hd : NoRatSqrt d) : QRatField.NoFieldSqrt d := by
  intro r heq
  have h1 : DZ.eq (DZ.mul (DZ.mul r.num r.num) DZ.one)
                  (DZ.mul (DZ.ofNat d) (QRat.mul r r).denZ) := heq
  have hL : DZ.eq (DZ.mul (DZ.mul r.num r.num) DZ.one) (DZ.mul r.num r.num) := DZ.mul_one _
  have hden : DZ.eq (QRat.mul r r).denZ (DZ.ofNat (r.den * r.den)) :=
    DZ.eq_trans (QRat.mul_denZ r r) (DZ.eq_symm (DZ.ofNat_mul r.den r.den))
  have hR : DZ.eq (DZ.mul (DZ.ofNat d) (QRat.mul r r).denZ)
                  (DZ.ofNat (d * (r.den * r.den))) :=
    DZ.eq_trans (DZ.mul_congr_right _ hden) (DZ.eq_symm (DZ.ofNat_mul d (r.den * r.den)))
  have hsq : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat (d * (r.den * r.den))) :=
    DZ.eq_trans (DZ.eq_symm hL) (DZ.eq_trans h1 hR)
  match nat_trichotomy r.num.p r.num.m with
  | Or.inl ⟨k, hk⟩ =>
    have hnum : DZ.eq r.num (DZ.neg (DZ.ofNat (k + 1))) := by
      show r.num.p + (k + 1) = 0 + r.num.m
      rw [nat_zero_add]
      exact hk
    have hnn : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat ((k + 1) * (k + 1))) :=
      DZ.eq_trans (DZ.mul_congr hnum hnum)
        (DZ.eq_trans (DZ.neg_mul _ _)
          (DZ.eq_trans (DZ.neg_congr (DZ.mul_neg _ _))
            (DZ.eq_symm (DZ.ofNat_mul (k + 1) (k + 1)))))
    have heqNat : (k + 1) * (k + 1) = d * (r.den * r.den) :=
      (DZ.ofNat_eq_iff _ _).mp (DZ.eq_trans (DZ.eq_symm hnn) hsq)
    exact hd (k + 1) r.den (QRat.den_pos r) heqNat
  | Or.inr (Or.inl hpm) =>
    have h0 : DZ.eq r.num DZ.zero := (DZ.eq_zero_iff r.num).mpr hpm
    have h00 : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat (0 * 0)) :=
      DZ.eq_trans (DZ.mul_congr h0 h0) (DZ.mul_zero DZ.zero)
    have heqNat : 0 * 0 = d * (r.den * r.den) :=
      (DZ.ofNat_eq_iff _ _).mp (DZ.eq_trans (DZ.eq_symm h00) hsq)
    exact hd 0 r.den (QRat.den_pos r) heqNat
  | Or.inr (Or.inr ⟨k, hk⟩) =>
    have hnum : DZ.eq r.num (DZ.ofNat (k + 1)) := by
      show r.num.p + 0 = (k + 1) + r.num.m
      rw [nat_add_zero, nat_add_comm]
      exact hk.symm
    have hnn : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat ((k + 1) * (k + 1))) :=
      DZ.eq_trans (DZ.mul_congr hnum hnum) (DZ.eq_symm (DZ.ofNat_mul (k + 1) (k + 1)))
    have heqNat : (k + 1) * (k + 1) = d * (r.den * r.den) :=
      (DZ.ofNat_eq_iff _ _).mp (DZ.eq_trans (DZ.eq_symm hnn) hsq)
    exact hd (k + 1) r.den (QRat.den_pos r) heqNat

theorem noFieldSqrt_to_qrat (F : OrderedSetoidField) {d : Nat} (hd : F.NoFieldSqrt d) :
    QRatField.NoFieldSqrt d := by
  intro r hr
  exact hd (F.ofQRat r) (F.eq_trans (F.eq_symm (F.ofQRat_mul r r)) (F.ofQRat_congr hr))

def bisectStep (d : Nat) (lo hi : QRat) : QRat × QRat :=
  match QRat.ltBool (QRat.mul (QRat.mid lo hi) (QRat.mid lo hi)) (QRat.ofNat d) with
  | true => (QRat.mid lo hi, hi)
  | false => (lo, QRat.mid lo hi)

theorem bisectStep_true (d : Nat) (lo hi : QRat)
    (h : QRat.ltBool (QRat.mul (QRat.mid lo hi) (QRat.mid lo hi)) (QRat.ofNat d) = true) :
    bisectStep d lo hi = (QRat.mid lo hi, hi) := by
  unfold bisectStep
  rw [h]

theorem bisectStep_false (d : Nat) (lo hi : QRat)
    (h : QRat.ltBool (QRat.mul (QRat.mid lo hi) (QRat.mid lo hi)) (QRat.ofNat d) = false) :
    bisectStep d lo hi = (lo, QRat.mid lo hi) := by
  unfold bisectStep
  rw [h]

def bisect (d : Nat) : Nat → QRat × QRat
  | 0 => (QRat.one, QRat.ofNat d)
  | n + 1 =>
    let p := bisect d n
    bisectStep d p.1 p.2

theorem bisect_invariants {d : Nat} (hd : QRatField.NoFieldSqrt d) :
    ∀ n : Nat,
      let lo := (bisect d n).1
      let hi := (bisect d n).2
      QRat.pos lo ∧ QRat.pos hi ∧
      QRat.lt (QRat.mul lo lo) (QRat.ofNat d) ∧
      QRat.lt (QRat.ofNat d) (QRat.mul hi hi) ∧
      QRat.eq (QRat.mul (QRat.ofNat (pow2 n)) (QRat.sub hi lo))
              (QRat.sub (QRat.ofNat d) QRat.one)
  | 0 => by
    have hd1 : NatLt 1 d := QRatField.noFieldSqrt_gt_one hd
    have hd0 : NatLt 0 d := QRatField.noFieldSqrt_pos hd
    have h1lt : QRat.lt (QRat.mul QRat.one QRat.one) (QRat.ofNat d) :=
      QRat.lt_congr (QRat.eq_symm (QRat.mul_one QRat.one)) (QRat.eq_refl (QRat.ofNat d))
        ((QRat.ofNat_lt_iff 1 d).mpr hd1)
    have hdlt : QRat.lt (QRat.ofNat d) (QRat.mul (QRat.ofNat d) (QRat.ofNat d)) := by
      have hnat : NatLt d (d * d) := by
        have h1 := nat_mul_lt_mul_right hd0 hd1
        rw [nat_one_mul] at h1
        exact h1
      exact QRat.lt_congr (QRat.eq_refl (QRat.ofNat d)) (QRat.ofNat_mul d d)
        ((QRat.ofNat_lt_iff d (d * d)).mpr hnat)
    exact ⟨nat_zero_lt_succ 0, (QRat.ofNat_pos_iff d).mpr hd0, h1lt, hdlt,
      QRat.one_mul (QRat.sub (QRat.ofNat d) QRat.one)⟩
  | n + 1 => by
    have ih := bisect_invariants hd n
    let lo := (bisect d n).1
    let hi := (bisect d n).2
    let m := QRat.mid lo hi
    have hlo_pos : QRat.pos lo := ih.1
    have hhi_pos : QRat.pos hi := ih.2.1
    have hlo2 : QRat.lt (QRat.mul lo lo) (QRat.ofNat d) := ih.2.2.1
    have hhi2 : QRat.lt (QRat.ofNat d) (QRat.mul hi hi) := ih.2.2.2.1
    have hwidth : QRat.eq (QRat.mul (QRat.ofNat (pow2 n)) (QRat.sub hi lo))
                          (QRat.sub (QRat.ofNat d) QRat.one) := ih.2.2.2.2
    have hm_pos : QRat.pos m := QRat.half_pos (QRat.pos_add hlo_pos hhi_pos)
    have htwo_sub_r : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.sub hi m)) (QRat.sub hi lo) := by
      have s1 := QRat.mul_sub (QRat.ofNat 2) hi m
      have s2 := QRat.sub_congr (QRatField.two_mul hi) (QRat.two_mul_half (QRat.add lo hi))
      have s3 := QRat.eq_trans (QRat.add_congr (QRat.eq_refl (QRat.add hi hi)) (QRat.neg_add lo hi))
        (QRat.eq_trans (QRat.add_assoc hi hi (QRat.add (QRat.neg lo) (QRat.neg hi)))
          (QRat.add_congr (QRat.eq_refl hi)
            (QRat.eq_trans (QRatField.add_left_comm hi (QRat.neg lo) (QRat.neg hi))
              (QRat.eq_trans (QRat.add_congr (QRat.eq_refl (QRat.neg lo)) (QRat.add_neg_self hi))
                (QRat.add_zero (QRat.neg lo))))))
      exact QRat.eq_trans s1 (QRat.eq_trans s2 s3)
    have htwo_sub_l : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.sub m lo)) (QRat.sub hi lo) := by
      have s1 := QRat.mul_sub (QRat.ofNat 2) m lo
      have s2 := QRat.sub_congr (QRat.two_mul_half (QRat.add lo hi)) (QRatField.two_mul lo)
      have s3 := QRat.eq_trans (QRat.add_congr (QRat.add_comm lo hi) (QRat.neg_add lo lo))
        (QRat.eq_trans (QRat.add_assoc hi lo (QRat.add (QRat.neg lo) (QRat.neg lo)))
          (QRat.add_congr (QRat.eq_refl hi)
            (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc lo (QRat.neg lo) (QRat.neg lo)))
              (QRat.eq_trans (QRat.add_congr (QRat.add_neg_self lo) (QRat.eq_refl (QRat.neg lo)))
                (QRat.zero_add (QRat.neg lo))))))
      exact QRat.eq_trans s1 (QRat.eq_trans s2 s3)
    have hpow : QRat.eq (QRat.ofNat (pow2 (n + 1))) (QRat.mul (QRat.ofNat (pow2 n)) (QRat.ofNat 2)) :=
      QRat.eq_trans (QRat.ofNat_add (pow2 n) (pow2 n))
        (QRat.eq_trans (QRat.eq_symm (QRatField.two_mul (QRat.ofNat (pow2 n))))
          (QRat.mul_comm (QRat.ofNat 2) (QRat.ofNat (pow2 n))))
    show QRat.pos (bisectStep d lo hi).1 ∧ QRat.pos (bisectStep d lo hi).2 ∧
      QRat.lt (QRat.mul (bisectStep d lo hi).1 (bisectStep d lo hi).1) (QRat.ofNat d) ∧
      QRat.lt (QRat.ofNat d) (QRat.mul (bisectStep d lo hi).2 (bisectStep d lo hi).2) ∧
      QRat.eq (QRat.mul (QRat.ofNat (pow2 (n + 1))) (QRat.sub (bisectStep d lo hi).2 (bisectStep d lo hi).1))
              (QRat.sub (QRat.ofNat d) QRat.one)
    match hb : QRat.ltBool (QRat.mul m m) (QRat.ofNat d) with
    | true =>
      rw [bisectStep_true d lo hi hb]
      have hm2 : QRat.lt (QRat.mul m m) (QRat.ofNat d) := (QRat.ltBool_true_iff _ _).mp hb
      have hw' : QRat.eq (QRat.mul (QRat.ofNat (pow2 (n + 1))) (QRat.sub hi m))
                         (QRat.sub (QRat.ofNat d) QRat.one) :=
        QRat.eq_trans (QRat.mul_congr hpow (QRat.eq_refl (QRat.sub hi m)))
          (QRat.eq_trans (QRat.mul_assoc (QRat.ofNat (pow2 n)) (QRat.ofNat 2) (QRat.sub hi m))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl (QRat.ofNat (pow2 n))) htwo_sub_r) hwidth))
      exact ⟨hm_pos, hhi_pos, hm2, hhi2, hw'⟩
    | false =>
      rw [bisectStep_false d lo hi hb]
      have hm2_le : QRat.le (QRat.ofNat d) (QRat.mul m m) := (QRat.ltBool_false_iff _ _).mp hb
      have hm2 : QRat.lt (QRat.ofNat d) (QRat.mul m m) :=
        match QRat.trichotomy (QRat.ofNat d) (QRat.mul m m) with
        | Or.inl hlt => hlt
        | Or.inr (Or.inl heq) => False.elim (hd m (QRat.eq_symm heq))
        | Or.inr (Or.inr hgt) => False.elim (QRat.not_le_of_lt hgt hm2_le)
      have hw' : QRat.eq (QRat.mul (QRat.ofNat (pow2 (n + 1))) (QRat.sub m lo))
                         (QRat.sub (QRat.ofNat d) QRat.one) :=
        QRat.eq_trans (QRat.mul_congr hpow (QRat.eq_refl (QRat.sub m lo)))
          (QRat.eq_trans (QRat.mul_assoc (QRat.ofNat (pow2 n)) (QRat.ofNat 2) (QRat.sub m lo))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl (QRat.ofNat (pow2 n))) htwo_sub_l) hwidth))
      exact ⟨hlo_pos, hm_pos, hlo2, hm2, hw'⟩

end MultiquadraticTower
