import MultiquadraticTower.QExt

/-!
  MultiquadraticTower.MultiQuad —
  Universal k-generator multiquadratic ordered-field tower Q(sqrt(d_1), ..., sqrt(d_k))
  built inductively over any generator list ds : List Nat satisfying zero-axiom
  Besicovitch independence (IndepList).

  Provides:
  1. NonemptySubprod / IndepList & Besicovitch inductive tower buildTower / MultiQuadOver / MultiQuad.
  2. Arbitrary-index generator access (ListIdx, genOfIdx, genOfIdx_sq, genOfIdx_pos)
     and arbitrary-generator deletion (removeIdx, noFieldSqrt_removeIdx).
  3. Exact (Z/2)^k sign-flip Galois automorphism group (SignMask, galoisAuto):
     XOR homomorphism, involutive, abelian, injective on all 2^k masks,
     and the Phantom Middle (maskAllTrue) flipping every generator while fixing every pairwise product.
  Zero Mathlib, zero axioms, zero Nat sub/div/mod, zero macros.
-/

namespace MultiquadraticTower

/-! ## Section 1: Besicovitch independence over generator lists -/

set_option genInjectivity false in
inductive NonemptySubprod : List Nat → Nat → Prop where
  | head (d : Nat) (ds : List Nat) : NonemptySubprod (d :: ds) d
  | skip (d : Nat) {ds : List Nat} {p : Nat} :
      NonemptySubprod ds p → NonemptySubprod (d :: ds) p
  | cons (d : Nat) {ds : List Nat} {p : Nat} :
      NonemptySubprod ds p → NonemptySubprod (d :: ds) (d * p)

def IndepList (F : OrderedSetoidField) (ds : List Nat) : Prop :=
  ∀ p : Nat, NonemptySubprod ds p → F.NoFieldSqrt p

theorem noFieldSqrt_congr_nat (F : OrderedSetoidField) {a b : Nat} (h : a = b)
    (hna : F.NoFieldSqrt a) : F.NoFieldSqrt b := by
  rw [← h]
  exact hna

theorem indepList_nil (F : OrderedSetoidField) : IndepList F [] := by
  intro p hp
  cases hp

theorem indepList_head {F : OrderedSetoidField} {d : Nat} {ds : List Nat}
    (h : IndepList F (d :: ds)) : F.NoFieldSqrt d :=
  h d (NonemptySubprod.head d ds)

theorem indepList_tail {F : OrderedSetoidField} {d : Nat} {ds : List Nat}
    (h : IndepList F (d :: ds)) : IndepList F ds :=
  fun p hp => h p (NonemptySubprod.skip d hp)

theorem nonemptySubprod_swap {a b : Nat} {ds : List Nat} {p : Nat}
    (h : NonemptySubprod (b :: a :: ds) p) :
    ∃ q : Nat, NonemptySubprod (a :: b :: ds) q ∧ q = p := by
  cases h with
  | head =>
    exact ⟨b, NonemptySubprod.skip a (NonemptySubprod.head b ds), rfl⟩
  | skip _ h1 =>
    cases h1 with
    | head => exact ⟨a, NonemptySubprod.head a (b :: ds), rfl⟩
    | skip _ h2 => exact ⟨p, NonemptySubprod.skip a (NonemptySubprod.skip b h2), rfl⟩
    | cons _ h2 => exact ⟨_, NonemptySubprod.cons a (NonemptySubprod.skip b h2), rfl⟩
  | cons _ h1 =>
    cases h1 with
    | head =>
      exact ⟨a * b, NonemptySubprod.cons a (NonemptySubprod.head b ds), nat_mul_comm a b⟩
    | skip _ h2 =>
      exact ⟨_, NonemptySubprod.skip a (NonemptySubprod.cons b h2), rfl⟩
    | cons _ h2 =>
      exact ⟨_, NonemptySubprod.cons a (NonemptySubprod.cons b h2), nat_mul_left_comm a b _⟩

theorem indepList_swap {F : OrderedSetoidField} {a b : Nat} {ds : List Nat}
    (h : IndepList F (a :: b :: ds)) : IndepList F (b :: a :: ds) := by
  intro p hp
  match nonemptySubprod_swap hp with
  | ⟨q, hq, hqp⟩ => exact noFieldSqrt_congr_nat F hqp (h q hq)

theorem indepList_mul_head {F : OrderedSetoidField} {b d : Nat} {ds : List Nat}
    (h : IndepList F (b :: d :: ds)) : IndepList F ((d * b) :: ds) := by
  intro p hp
  cases hp with
  | head =>
    exact noFieldSqrt_congr_nat F (nat_mul_comm b d)
      (h (b * d) (NonemptySubprod.cons b (NonemptySubprod.head d ds)))
  | skip _ h1 =>
    exact h p (NonemptySubprod.skip b (NonemptySubprod.skip d h1))
  | cons _ h1 =>
    rename_i q
    have heq : b * (d * q) = (d * b) * q :=
      Eq.trans (nat_mul_assoc b d q).symm (congrArg (fun t => t * q) (nat_mul_comm b d))
    exact noFieldSqrt_congr_nat F heq
      (h (b * (d * q)) (NonemptySubprod.cons b (NonemptySubprod.cons d h1)))

/-! ## Section 2: Inductive multiquadratic tower (bundled Besicovitch step) -/

set_option genInjectivity false in
structure TowerLevel (F : OrderedSetoidField) (ds : List Nat) where
  field : OrderedSetoidField
  liftsNoSqrt : ∀ b : Nat, IndepList F (b :: ds) → field.NoFieldSqrt b

def buildTower (F : OrderedSetoidField) :
    (ds : List Nat) → IndepList F ds → TowerLevel F ds
  | [], _ =>
    { field := F
      liftsNoSqrt := fun _ hb => indepList_head hb }
  | d :: ds, hind =>
    let prev := buildTower F ds (indepList_tail hind)
    let hnd : prev.field.NoFieldSqrt d := prev.liftsNoSqrt d hind
    { field := QExt prev.field d hnd
      liftsNoSqrt := fun b hb =>
        noFieldSqrt_lift prev.field hnd
          (prev.liftsNoSqrt b (indepList_tail (indepList_swap hb)))
          (prev.liftsNoSqrt (d * b) (indepList_mul_head hb)) }

def MultiQuadOver (F : OrderedSetoidField) (ds : List Nat) (hind : IndepList F ds) :
    OrderedSetoidField :=
  (buildTower F ds hind).field

def MultiQuad (ds : List Nat) (hind : IndepList QRatField ds) : OrderedSetoidField :=
  MultiQuadOver QRatField ds hind

theorem noFieldSqrt_multiQuadOver (F : OrderedSetoidField) {ds : List Nat}
    (hind : IndepList F ds) {b : Nat} (hb : IndepList F (b :: ds)) :
    (MultiQuadOver F ds hind).NoFieldSqrt b :=
  (buildTower F ds hind).liftsNoSqrt b hb

theorem noFieldSqrt_multiQuad {ds : List Nat} (hind : IndepList QRatField ds)
    {b : Nat} (hb : IndepList QRatField (b :: ds)) :
    (MultiQuad ds hind).NoFieldSqrt b :=
  noFieldSqrt_multiQuadOver QRatField hind hb

/-- Step embedding from the (k-1)-generator subfield into the k-generator tower. -/
def embStep (F : OrderedSetoidField) {d : Nat} {ds : List Nat} (hind : IndepList F (d :: ds)) :
    (MultiQuadOver F ds (indepList_tail hind)).K → (MultiQuadOver F (d :: ds) hind).K :=
  ExtPair.emb (MultiQuadOver F ds (indepList_tail hind))

theorem embStep_congr (F : OrderedSetoidField) {d : Nat} {ds : List Nat}
    (hind : IndepList F (d :: ds))
    {x y : (MultiQuadOver F ds (indepList_tail hind)).K}
    (h : (MultiQuadOver F ds (indepList_tail hind)).eq x y) :
    (MultiQuadOver F (d :: ds) hind).eq (embStep F hind x) (embStep F hind y) :=
  ⟨h, (MultiQuadOver F ds (indepList_tail hind)).eq_refl _⟩

theorem embStep_lt (F : OrderedSetoidField) {d : Nat} {ds : List Nat}
    (hind : IndepList F (d :: ds))
    (x y : (MultiQuadOver F ds (indepList_tail hind)).K) :
    (MultiQuadOver F ds (indepList_tail hind)).lt x y ↔
      (MultiQuadOver F (d :: ds) hind).lt (embStep F hind x) (embStep F hind y) :=
  ExtPair.emb_lt (MultiQuadOver F ds (indepList_tail hind)) d x y

theorem embStep_ofQRat (F : OrderedSetoidField) {d : Nat} {ds : List Nat}
    (hind : IndepList F (d :: ds)) (q : QRat) :
    (MultiQuadOver F (d :: ds) hind).eq
      (embStep F hind ((MultiQuadOver F ds (indepList_tail hind)).ofQRat q))
      ((MultiQuadOver F (d :: ds) hind).ofQRat q) :=
  (MultiQuadOver F (d :: ds) hind).eq_refl _

/-- Embedding of the base field F into MultiQuadOver F ds hind. -/
def embBase (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → F.K → (MultiQuadOver F ds hind).K
  | [], _, x => x
  | _ :: _, hind, x => embStep F hind (embBase F (indepList_tail hind) x)

theorem embBase_lt (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → (x y : F.K) →
      (F.lt x y ↔ (MultiQuadOver F ds hind).lt (embBase F hind x) (embBase F hind y))
  | [], _, _, _ => Iff.rfl
  | _ :: _, hind, x, y =>
    Iff.trans (embBase_lt F (indepList_tail hind) x y)
      (embStep_lt F hind (embBase F (indepList_tail hind) x) (embBase F (indepList_tail hind) y))

/-! ## Section 3: Generator indexing, deletion, and square-root witnesses -/

set_option genInjectivity false in
inductive ListIdx : List Nat → Nat → Type where
  | here {d : Nat} {ds : List Nat} : ListIdx (d :: ds) d
  | there {d d' : Nat} {ds : List Nat} : ListIdx ds d' → ListIdx (d :: ds) d'

def removeIdx : (ds : List Nat) → {d' : Nat} → ListIdx ds d' → List Nat
  | _ :: ds, _, ListIdx.here => ds
  | d :: ds, _, ListIdx.there idx => d :: removeIdx ds idx

theorem nonemptySubprod_bring_front :
    ∀ {ds : List Nat} {d' : Nat} (idx : ListIdx ds d') {p : Nat},
      NonemptySubprod (d' :: removeIdx ds idx) p →
      ∃ q : Nat, NonemptySubprod ds q ∧ q = p
  | _ :: _, _, ListIdx.here, p, hp => ⟨p, hp, rfl⟩
  | d :: ds', d', ListIdx.there idx', p, hp => by
    match nonemptySubprod_swap hp with
    | ⟨r, hr, hrp⟩ =>
      cases hr with
      | head =>
        exact ⟨d, NonemptySubprod.head d ds', hrp⟩
      | skip _ h1 =>
        match nonemptySubprod_bring_front idx' h1 with
        | ⟨q, hq, hqr⟩ =>
          exact ⟨q, NonemptySubprod.skip d hq, Eq.trans hqr hrp⟩
      | cons _ h1 =>
        match nonemptySubprod_bring_front idx' h1 with
        | ⟨q, hq, hqr⟩ =>
          exact ⟨d * q, NonemptySubprod.cons d hq,
            Eq.trans (congrArg (fun t => d * t) hqr) hrp⟩

theorem indepList_bring_front {F : OrderedSetoidField} {ds : List Nat} {d' : Nat}
    (hind : IndepList F ds) (idx : ListIdx ds d') :
    IndepList F (d' :: removeIdx ds idx) := by
  intro p hp
  match nonemptySubprod_bring_front idx hp with
  | ⟨q, hq, hqp⟩ => exact noFieldSqrt_congr_nat F hqp (hind q hq)

theorem indepList_remove {F : OrderedSetoidField} {ds : List Nat} {d' : Nat}
    (hind : IndepList F ds) (idx : ListIdx ds d') :
    IndepList F (removeIdx ds idx) :=
  indepList_tail (indepList_bring_front hind idx)

theorem noFieldSqrt_removeIdx (F : OrderedSetoidField) {ds : List Nat} {d' : Nat}
    (hind : IndepList F ds) (idx : ListIdx ds d') :
    (MultiQuadOver F (removeIdx ds idx) (indepList_remove hind idx)).NoFieldSqrt d' :=
  noFieldSqrt_multiQuadOver F (indepList_remove hind idx) (indepList_bring_front hind idx)

/-- The canonical positive generator sqrt(d') inside MultiQuadOver F ds hind. -/
def genOfIdx (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → {d' : Nat} →
    ListIdx ds d' → (MultiQuadOver F ds hind).K
  | _ :: _, hind, _, ListIdx.here =>
    ExtPair.gen (MultiQuadOver F _ (indepList_tail hind))
  | _ :: _, hind, _, ListIdx.there idx' =>
    embStep F hind (genOfIdx F (indepList_tail hind) idx')

theorem genOfIdx_sq (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → {d' : Nat} → (idx : ListIdx ds d') →
      (MultiQuadOver F ds hind).eq
        ((MultiQuadOver F ds hind).mul (genOfIdx F hind idx) (genOfIdx F hind idx))
        ((MultiQuadOver F ds hind).ofNat d')
  | d :: ds, hind, _, ListIdx.here =>
    ExtPair.gen_mul_gen (MultiQuadOver F ds (indepList_tail hind)) d
  | d :: ds, hind, d', ListIdx.there idx' => by
    let P := MultiQuadOver F ds (indepList_tail hind)
    let g := genOfIdx F (indepList_tail hind) idx'
    have ih : P.eq (P.mul g g) (P.ofNat d') := genOfIdx_sq F (indepList_tail hind) idx'
    have hmul : ExtPair.eq P (ExtPair.mul P d (ExtPair.emb P g) (ExtPair.emb P g))
                             (ExtPair.emb P (P.mul g g)) :=
      ExtPair.eq_symm P (ExtPair.emb_mul P d g g)
    exact ExtPair.eq_trans P hmul ⟨ih, P.eq_refl P.zero⟩

theorem genOfIdx_pos (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → {d' : Nat} → (idx : ListIdx ds d') →
      (MultiQuadOver F ds hind).Pos (genOfIdx F hind idx)
  | d :: ds, hind, _, ListIdx.here => by
    let P := MultiQuadOver F ds (indepList_tail hind)
    have hsub : ExtPair.eq P (ExtPair.sub P (ExtPair.gen P) (ExtPair.zero P)) (ExtPair.gen P) :=
      ⟨P.eq_trans (P.add_congr (P.eq_refl P.zero) P.neg_zero) (P.add_zero P.zero),
       P.eq_trans (P.add_congr (P.eq_refl P.one) P.neg_zero) (P.add_zero P.one)⟩
    have hpos : ExtPair.Pos P d (ExtPair.gen P) :=
      Or.inl ⟨Or.inr (P.eq_refl P.zero), Or.inl P.zero_lt_one, Or.inr P.zero_lt_one⟩
    exact ExtPair.pos_congr P d (ExtPair.eq_symm P hsub) hpos
  | _ :: ds, hind, _, ListIdx.there idx' =>
    (embStep_lt F hind _ _).mp (genOfIdx_pos F (indepList_tail hind) idx')

/-! ## Section 4: Exact (Z/2)^k sign-flip Galois automorphism group -/

def towerDim : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * towerDim n

set_option genInjectivity false in
inductive SignMask : List Nat → Type where
  | nil : SignMask []
  | cons (flip : Bool) {d : Nat} {ds : List Nat} : SignMask ds → SignMask (d :: ds)

def maskAllFalse : (ds : List Nat) → SignMask ds
  | [] => SignMask.nil
  | _ :: ds => SignMask.cons false (maskAllFalse ds)

def maskAllTrue : (ds : List Nat) → SignMask ds
  | [] => SignMask.nil
  | _ :: ds => SignMask.cons true (maskAllTrue ds)

def maskSingle : {ds : List Nat} → {d' : Nat} → ListIdx ds d' → SignMask ds
  | _ :: ds, _, ListIdx.here => SignMask.cons true (maskAllFalse ds)
  | _ :: _, _, ListIdx.there idx' => SignMask.cons false (maskSingle idx')

def maskXor : {ds : List Nat} → SignMask ds → SignMask ds → SignMask ds
  | [], SignMask.nil, SignMask.nil => SignMask.nil
  | _ :: _, SignMask.cons b1 m1, SignMask.cons b2 m2 =>
    SignMask.cons (xor b1 b2) (maskXor m1 m2)

def maskBit : {ds : List Nat} → SignMask ds → {d' : Nat} → ListIdx ds d' → Bool
  | _ :: _, SignMask.cons b _, _, ListIdx.here => b
  | _ :: _, SignMask.cons _ m, _, ListIdx.there idx' => maskBit m idx'

theorem bool_xor_self (b : Bool) : xor b b = false := by
  cases b <;> rfl

theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maskXor_self : {ds : List Nat} → (m : SignMask ds) → maskXor m m = maskAllFalse ds
  | [], SignMask.nil => rfl
  | _ :: _, SignMask.cons b m => by
    change SignMask.cons (xor b b) (maskXor m m) = SignMask.cons false (maskAllFalse _)
    rw [bool_xor_self b, maskXor_self m]

theorem maskXor_comm :
    {ds : List Nat} → (m1 m2 : SignMask ds) → maskXor m1 m2 = maskXor m2 m1
  | [], SignMask.nil, SignMask.nil => rfl
  | _ :: _, SignMask.cons b1 m1, SignMask.cons b2 m2 => by
    change SignMask.cons (xor b1 b2) (maskXor m1 m2) = SignMask.cons (xor b2 b1) (maskXor m2 m1)
    rw [bool_xor_comm b1 b2, maskXor_comm m1 m2]

theorem maskXor_assoc :
    {ds : List Nat} → (m1 m2 m3 : SignMask ds) →
      maskXor (maskXor m1 m2) m3 = maskXor m1 (maskXor m2 m3)
  | [], SignMask.nil, SignMask.nil, SignMask.nil => rfl
  | _ :: _, SignMask.cons b1 m1, SignMask.cons b2 m2, SignMask.cons b3 m3 => by
    change SignMask.cons (xor (xor b1 b2) b3) (maskXor (maskXor m1 m2) m3) =
           SignMask.cons (xor b1 (xor b2 b3)) (maskXor m1 (maskXor m2 m3))
    rw [bool_xor_assoc b1 b2 b3, maskXor_assoc m1 m2 m3]

theorem maskBit_allFalse :
    {ds : List Nat} → {d' : Nat} → (idx : ListIdx ds d') →
      maskBit (maskAllFalse ds) idx = false
  | _ :: _, _, ListIdx.here => rfl
  | _ :: _, _, ListIdx.there idx' => maskBit_allFalse idx'

theorem maskBit_allTrue :
    {ds : List Nat} → {d' : Nat} → (idx : ListIdx ds d') →
      maskBit (maskAllTrue ds) idx = true
  | _ :: _, _, ListIdx.here => rfl
  | _ :: _, _, ListIdx.there idx' => maskBit_allTrue idx'

theorem maskBit_single_self :
    {ds : List Nat} → {d' : Nat} → (idx : ListIdx ds d') →
      maskBit (maskSingle idx) idx = true
  | _ :: _, _, ListIdx.here => rfl
  | _ :: _, _, ListIdx.there idx' => maskBit_single_self idx'

/-- Explicit list of all 2^k sign masks (no NatOps). -/
def listMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: listMap f xs

def listAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: listAppend xs ys

theorem listMap_length {α β : Type} (f : α → β) :
    ∀ xs : List α, (listMap f xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listMap_length f xs)

theorem listAppend_length {α : Type} :
    ∀ xs ys : List α, (listAppend xs ys).length = xs.length + ys.length
  | [], ys => (nat_zero_add ys.length).symm
  | _ :: xs, ys =>
    Eq.trans (congrArg Nat.succ (listAppend_length xs ys)) (nat_succ_add xs.length ys.length).symm

def enumMasks : (ds : List Nat) → List (SignMask ds)
  | [] => [SignMask.nil]
  | _ :: ds =>
    listAppend
      (listMap (SignMask.cons false) (enumMasks ds))
      (listMap (SignMask.cons true) (enumMasks ds))

theorem enumMasks_length : ∀ ds : List Nat, (enumMasks ds).length = towerDim ds.length
  | [] => rfl
  | _ :: ds => by
    change (listAppend
      (listMap (SignMask.cons false) (enumMasks ds))
      (listMap (SignMask.cons true) (enumMasks ds))).length = 2 * towerDim ds.length
    rw [listAppend_length, listMap_length, listMap_length, enumMasks_length ds]
    change towerDim ds.length + towerDim ds.length = 2 * towerDim ds.length
    rw [nat_succ_mul 1 (towerDim ds.length), nat_one_mul (towerDim ds.length)]

/-- The exact (Z/2)^k field automorphism corresponding to sign mask m. -/
def galoisAuto (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → SignMask ds →
      FieldAuto (MultiQuadOver F ds hind)
  | [], _, SignMask.nil => idAuto F
  | d :: ds, hind, SignMask.cons flip m' =>
    let prev := buildTower F ds (indepList_tail hind)
    liftAuto prev.field d (prev.liftsNoSqrt d hind) (galoisAuto F (indepList_tail hind) m') flip

theorem fieldAuto_eq_refl {F : OrderedSetoidField} (φ : FieldAuto F) : FieldAuto.eq φ φ :=
  fun x => F.eq_refl (φ.fn x)

theorem fieldAuto_eq_trans {F : OrderedSetoidField} {φ ψ χ : FieldAuto F}
    (h1 : FieldAuto.eq φ ψ) (h2 : FieldAuto.eq ψ χ) : FieldAuto.eq φ χ :=
  fun x => F.eq_trans (h1 x) (h2 x)

theorem liftAuto_congr (F : OrderedSetoidField) (d : Nat) (hnd : F.NoFieldSqrt d)
    {φ ψ : FieldAuto F} (h : FieldAuto.eq φ ψ) (flip : Bool) :
    FieldAuto.eq (liftAuto F d hnd φ flip) (liftAuto F d hnd ψ flip) :=
  fun x => ⟨h x.u, applySign_congr F flip (h x.v)⟩

theorem galoisAuto_id (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) →
      FieldAuto.eq (galoisAuto F hind (maskAllFalse ds)) (idAuto (MultiQuadOver F ds hind))
  | [], _ => fieldAuto_eq_refl (idAuto F)
  | d :: ds, hind =>
    let prev := buildTower F ds (indepList_tail hind)
    fieldAuto_eq_trans
      (liftAuto_congr prev.field d (prev.liftsNoSqrt d hind)
        (galoisAuto_id F (indepList_tail hind)) false)
      (liftAuto_id prev.field d (prev.liftsNoSqrt d hind))

theorem galoisAuto_comp (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → (m1 m2 : SignMask ds) →
      FieldAuto.eq
        (compAuto (galoisAuto F hind m1) (galoisAuto F hind m2))
        (galoisAuto F hind (maskXor m1 m2))
  | [], _, SignMask.nil, SignMask.nil => fieldAuto_eq_refl (idAuto F)
  | d :: ds, hind, SignMask.cons b1 m1, SignMask.cons b2 m2 =>
    let prev := buildTower F ds (indepList_tail hind)
    fieldAuto_eq_trans
      (liftAuto_comp prev.field d (prev.liftsNoSqrt d hind)
        (galoisAuto F (indepList_tail hind) m1) (galoisAuto F (indepList_tail hind) m2) b1 b2)
      (liftAuto_congr prev.field d (prev.liftsNoSqrt d hind)
        (galoisAuto_comp F (indepList_tail hind) m1 m2) (xor b1 b2))

theorem galoisAuto_involutive (F : OrderedSetoidField) {ds : List Nat}
    (hind : IndepList F ds) (m : SignMask ds) :
    FieldAuto.eq
      (compAuto (galoisAuto F hind m) (galoisAuto F hind m))
      (idAuto (MultiQuadOver F ds hind)) := by
  have h1 := galoisAuto_comp F hind m m
  rw [maskXor_self m] at h1
  exact fieldAuto_eq_trans h1 (galoisAuto_id F hind)

theorem galoisAuto_comm (F : OrderedSetoidField) {ds : List Nat}
    (hind : IndepList F ds) (m1 m2 : SignMask ds) :
    FieldAuto.eq
      (compAuto (galoisAuto F hind m1) (galoisAuto F hind m2))
      (compAuto (galoisAuto F hind m2) (galoisAuto F hind m1)) := by
  have h1 := galoisAuto_comp F hind m1 m2
  have h2 := galoisAuto_comp F hind m2 m1
  rw [maskXor_comm m1 m2] at h1
  exact fieldAuto_eq_trans h1 (fun x => (MultiQuadOver F ds hind).eq_symm (h2 x))

theorem embStep_applySign (F : OrderedSetoidField) {d : Nat} {ds : List Nat}
    (hind : IndepList F (d :: ds)) (b : Bool)
    (x : (MultiQuadOver F ds (indepList_tail hind)).K) :
    (MultiQuadOver F (d :: ds) hind).eq
      (embStep F hind (applySign (MultiQuadOver F ds (indepList_tail hind)) b x))
      (applySign (MultiQuadOver F (d :: ds) hind) b (embStep F hind x)) :=
  let P := MultiQuadOver F ds (indepList_tail hind)
  match b with
  | false => ⟨P.eq_refl x, P.eq_refl P.zero⟩
  | true => ⟨P.eq_refl (P.neg x), P.eq_symm P.neg_zero⟩

theorem galoisAuto_genOfIdx (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → (m : SignMask ds) →
    {d' : Nat} → (idx : ListIdx ds d') →
      (MultiQuadOver F ds hind).eq
        ((galoisAuto F hind m).fn (genOfIdx F hind idx))
        (applySign (MultiQuadOver F ds hind) (maskBit m idx) (genOfIdx F hind idx))
  | d :: ds, hind, SignMask.cons false m', _, ListIdx.here =>
    let prev := buildTower F ds (indepList_tail hind)
    liftAuto_gen_false prev.field d (prev.liftsNoSqrt d hind) (galoisAuto F (indepList_tail hind) m')
  | d :: ds, hind, SignMask.cons true m', _, ListIdx.here =>
    let prev := buildTower F ds (indepList_tail hind)
    liftAuto_gen_true prev.field d (prev.liftsNoSqrt d hind) (galoisAuto F (indepList_tail hind) m')
  | d :: ds, hind, SignMask.cons b m', _, ListIdx.there idx' => by
    let prev := buildTower F ds (indepList_tail hind)
    let P := prev.field
    let φ := galoisAuto F (indepList_tail hind) m'
    let g := genOfIdx F (indepList_tail hind) idx'
    have ih : P.eq (φ.fn g) (applySign P (maskBit m' idx') g) :=
      galoisAuto_genOfIdx F (indepList_tail hind) m' idx'
    have h0 : P.eq (applySign P b (φ.fn P.zero)) P.zero :=
      P.eq_trans (applySign_congr P b φ.map_zero) (applySign_zero P b)
    have hstep : ExtPair.eq P ⟨φ.fn g, applySign P b (φ.fn P.zero)⟩
                              (embStep F hind (applySign P (maskBit m' idx') g)) :=
      ⟨ih, h0⟩
    exact ExtPair.eq_trans P hstep (embStep_applySign F hind (maskBit m' idx') g)

/-- All 2^k automorphisms in (Z/2)^k are pairwise distinct on MultiQuadOver F ds. -/
theorem galoisAuto_injective (F : OrderedSetoidField) :
    {ds : List Nat} → (hind : IndepList F ds) → {m1 m2 : SignMask ds} →
      FieldAuto.eq (galoisAuto F hind m1) (galoisAuto F hind m2) → m1 = m2
  | [], _, SignMask.nil, SignMask.nil, _ => rfl
  | d :: ds, hind, SignMask.cons b1 m1, SignMask.cons b2 m2, heq => by
    let prev := buildTower F ds (indepList_tail hind)
    let K := MultiQuadOver F (d :: ds) hind
    have hgen_pos : K.Pos (genOfIdx F hind ListIdx.here) := genOfIdx_pos F hind ListIdx.here
    have h1 := galoisAuto_genOfIdx F hind (SignMask.cons b1 m1) ListIdx.here
    have h2 := galoisAuto_genOfIdx F hind (SignMask.cons b2 m2) ListIdx.here
    have hgen_eq := K.eq_trans (K.eq_symm h1) (K.eq_trans (heq (genOfIdx F hind ListIdx.here)) h2)
    have hb : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · have hneg_pos : K.Pos (K.neg (genOfIdx F hind ListIdx.here)) :=
          K.pos_congr hgen_eq hgen_pos
        exact False.elim (K.pos_not_zero (K.pos_add hgen_pos hneg_pos) (K.add_neg_self _))
      · have hneg_pos : K.Pos (K.neg (genOfIdx F hind ListIdx.here)) :=
          K.pos_congr (K.eq_symm hgen_eq) hgen_pos
        exact False.elim (K.pos_not_zero (K.pos_add hgen_pos hneg_pos) (K.add_neg_self _))
      · rfl
    have htail : FieldAuto.eq (galoisAuto F (indepList_tail hind) m1)
                              (galoisAuto F (indepList_tail hind) m2) :=
      fun x => (heq (ExtPair.emb prev.field x)).1
    have hm : m1 = m2 := galoisAuto_injective F (indepList_tail hind) htail
    rw [hb, hm]

/-- The Phantom Middle involution: flips every generator sqrt(d_i) -> -sqrt(d_i). -/
def phantomMiddle (F : OrderedSetoidField) {ds : List Nat} (hind : IndepList F ds) :
    FieldAuto (MultiQuadOver F ds hind) :=
  galoisAuto F hind (maskAllTrue ds)

theorem phantomMiddle_flips_gen (F : OrderedSetoidField) {ds : List Nat}
    (hind : IndepList F ds) {d' : Nat} (idx : ListIdx ds d') :
    (MultiQuadOver F ds hind).eq
      ((phantomMiddle F hind).fn (genOfIdx F hind idx))
      ((MultiQuadOver F ds hind).neg (genOfIdx F hind idx)) := by
  have h := galoisAuto_genOfIdx F hind (maskAllTrue ds) idx
  rw [maskBit_allTrue idx] at h
  exact h

theorem phantomMiddle_fixes_pair_prod (F : OrderedSetoidField) {ds : List Nat}
    (hind : IndepList F ds) {d1 d2 : Nat}
    (i : ListIdx ds d1) (j : ListIdx ds d2) :
    (MultiQuadOver F ds hind).eq
      ((phantomMiddle F hind).fn
        ((MultiQuadOver F ds hind).mul (genOfIdx F hind i) (genOfIdx F hind j)))
      ((MultiQuadOver F ds hind).mul (genOfIdx F hind i) (genOfIdx F hind j)) := by
  let K := MultiQuadOver F ds hind
  let σ := phantomMiddle F hind
  let gi := genOfIdx F hind i
  let gj := genOfIdx F hind j
  exact K.eq_trans (σ.map_mul gi gj)
    (K.eq_trans (K.mul_congr (phantomMiddle_flips_gen F hind i) (phantomMiddle_flips_gen F hind j))
      (K.neg_mul_neg gi gj))

end MultiquadraticTower
