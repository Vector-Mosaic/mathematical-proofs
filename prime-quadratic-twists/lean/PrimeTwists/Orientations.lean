module

public import Mathlib

@[expose] public section

/-!
# Algebra for the oriented CM count

The local calculations here use integer representatives of the level scalars
and the alternating form of Weil pairing exponents. The finite sums use the
actual action of a finite group on each norm shell. The geometric construction
of the shells and CM lifting are separate inputs.
-/

namespace PrimeTwists.Orientations

section Level

/-- The polynomial for the action of the integral generator. -/
def generatorPolynomial (c a : ℤ) : ℤ := a ^ 2 - a + c

/-- The label of its trace-zero generator. -/
def label (a : ℤ) : ℤ := 2 * a - 1

theorem label_opposite (a : ℤ) : label (1 - a) = -label a := by
  unfold label
  ring

/-- The orientation scales by an odd multiplier, including negative multipliers. -/
theorem label_scale (a u : ℤ) (hu : Odd u) :
    label (u * a + (1 - u) / 2) = u * label a := by
  obtain ⟨k, rfl⟩ := hu
  rw [show (1 - (2 * k + 1)) / 2 = -k by omega]
  unfold label
  ring

/-- The extra binary digit makes the label faithful even for a subgroup of order two. -/
theorem dyadic_label_iff (e : ℕ) (a b : ℤ) :
    label a ≡ label b [ZMOD 2 ^ (e + 1)] ↔ a ≡ b [ZMOD 2 ^ e] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, pow_succ',
    show label b - label a = 2 * (b - a) by unfold label; ring]
  exact mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)

/-- Testing the square of a dyadic label requires one further binary digit. -/
theorem dyadic_square_iff (e : ℕ) (c a : ℤ) :
    1 - 4 * c ≡ label a ^ 2 [ZMOD 2 ^ (e + 2)] ↔
      (2 : ℤ) ^ e ∣ generatorPolynomial c a := by
  rw [Int.modEq_iff_dvd, pow_add,
    show label a ^ 2 - (1 - 4 * c) = 4 * generatorPolynomial c a by
      unfold label generatorPolynomial
      ring,
    show (2 : ℤ) ^ e * 2 ^ 2 = 4 * 2 ^ e by ring]
  exact mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)

/-- Factorization of the difference of two generator polynomials classifies
all roots modulo a prime power whenever one root is simple. -/
theorem roots_at_prime_power {p c a : ℤ} (hp : Prime p) (e : ℕ)
    (ha : p ^ e ∣ generatorPolynomial c a) (hd : ¬p ∣ label a) (b : ℤ) :
    p ^ e ∣ generatorPolynomial c b ↔
      b ≡ a [ZMOD p ^ e] ∨ b ≡ 1 - a [ZMOD p ^ e] := by
  have hf : generatorPolynomial c b - generatorPolynomial c a =
      (b - a) * (b + a - 1) := by
    unfold generatorPolynomial
    ring
  have h₁ : b ≡ a [ZMOD p ^ e] ↔ p ^ e ∣ b - a := by
    rw [Int.modEq_iff_dvd, ← neg_sub b a, dvd_neg]
  have h₂ : b ≡ 1 - a [ZMOD p ^ e] ↔ p ^ e ∣ b + a - 1 := by
    rw [Int.modEq_iff_dvd, show 1 - a - b = -(b + a - 1) by ring, dvd_neg]
  rw [h₁, h₂]
  constructor
  · intro hb
    have hprod := hf ▸ dvd_sub hb ha
    by_cases hx : p ∣ b - a
    · have hy : ¬p ∣ b + a - 1 := by
        intro hy
        apply hd
        rw [show label a = (b + a - 1) - (b - a) by unfold label; ring]
        exact dvd_sub hy hx
      exact Or.inl (hp.pow_dvd_of_dvd_mul_right e hy hprod)
    · exact Or.inr (hp.pow_dvd_of_dvd_mul_left e hx hprod)
  · intro h
    have hdif : p ^ e ∣ generatorPolynomial c b - generatorPolynomial c a := by
      rw [hf]
      exact h.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    simpa only [sub_add_cancel] using dvd_add hdif ha

/-- A direct binary lift. Adding the error to a root squares the error up
to an even multiple. -/
theorem dyadic_lift (c : ℤ) (hc : 2 ∣ c) (e : ℕ) :
    ∃ a : ℤ, (2 : ℤ) ^ (e + 1) ∣ generatorPolynomial c a := by
  induction e with
  | zero =>
    exact ⟨0, by simpa [generatorPolynomial] using hc⟩
  | succ e ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + generatorPolynomial c a, ?_⟩
    have he : 2 ∣ generatorPolynomial c a :=
      dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero e)) ha
    rw [show generatorPolynomial c (a + generatorPolynomial c a) =
      generatorPolynomial c a * (2 * a + generatorPolynomial c a) by
        unfold generatorPolynomial
        ring, pow_succ]
    exact mul_dvd_mul ha (dvd_add (dvd_mul_right 2 a) he)

/-- At every positive binary exponent there are exactly two roots. Their
labels are opposite and distinct modulo twice the subgroup order. -/
theorem dyadic_orientations (c : ℤ) (hc : 2 ∣ c) (e : ℕ) :
    ∃ a : ℤ, (2 : ℤ) ^ (e + 1) ∣ generatorPolynomial c a ∧
      ¬(label a ≡ -label a [ZMOD 2 ^ (e + 2)]) ∧
      ∀ b : ℤ, (2 : ℤ) ^ (e + 1) ∣ generatorPolynomial c b ↔
        label b ≡ label a [ZMOD 2 ^ (e + 2)] ∨
        label b ≡ -label a [ZMOD 2 ^ (e + 2)] := by
  obtain ⟨a, ha⟩ := dyadic_lift c hc e
  have hd : ¬2 ∣ label a := by unfold label; omega
  refine ⟨a, ha, ?_, ?_⟩
  · rw [← label_opposite, dyadic_label_iff]
    intro h
    have h' := Int.ModEq.of_dvd (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero e)) h
    rw [Int.modEq_iff_dvd] at h'
    omega
  · intro b
    rw [← label_opposite, dyadic_label_iff, dyadic_label_iff]
    exact roots_at_prime_power Int.prime_two _ ha hd b

end Level

section OddLevel

theorem odd_label_iff {p : ℤ} (hp : Prime p) (ho : ¬p ∣ 2) (e : ℕ) (a b : ℤ) :
    label a ≡ label b [ZMOD p ^ e] ↔ a ≡ b [ZMOD p ^ e] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
    show label b - label a = 2 * (b - a) by unfold label; ring]
  exact ⟨hp.pow_dvd_of_dvd_mul_left e ho, (fun h => dvd_mul_of_dvd_right h _)⟩

/-- A unit square root of the discriminant modulo an odd prime power
gives exactly the two permitted, distinct and opposite labels. -/
theorem odd_orientations {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : ℕ) (c t : ℤ) (ht : 1 - 4 * c ≡ t ^ 2 [ZMOD (p : ℤ) ^ (e + 1)])
    (hu : ¬(p : ℤ) ∣ t) :
    ∃ a : ℤ, (p : ℤ) ^ (e + 1) ∣ generatorPolynomial c a ∧
      ¬(label a ≡ -label a [ZMOD (p : ℤ) ^ (e + 1)]) ∧
      ∀ b : ℤ, (p : ℤ) ^ (e + 1) ∣ generatorPolynomial c b ↔
        label b ≡ label a [ZMOD (p : ℤ) ^ (e + 1)] ∨
        label b ≡ -label a [ZMOD (p : ℤ) ^ (e + 1)] := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have ho : ¬(p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have he : ∃ a : ℤ, label a ≡ t [ZMOD (p : ℤ) ^ (e + 1)] := by
    have hodd : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two hp2
    have hq : (p : ℤ) ^ (e + 1) % 2 = 1 := Int.odd_iff.mp hodd.pow
    by_cases h : t % 2 = 1
    · refine ⟨(t + 1) / 2, ?_⟩
      rw [show label ((t + 1) / 2) = t by unfold label; omega]
    · refine ⟨(t + (p : ℤ) ^ (e + 1) + 1) / 2, ?_⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      unfold label
      omega
  obtain ⟨a, hal⟩ := he
  have hd : ¬(p : ℤ) ∣ label a := by
    intro h
    have h' := Int.ModEq.of_dvd (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero e)) hal
    apply hu
    simpa using dvd_add (Int.modEq_iff_dvd.mp h') h
  have ha : (p : ℤ) ^ (e + 1) ∣ generatorPolynomial c a := by
    have hfour : ¬(p : ℤ) ∣ (2 : ℤ) ^ 2 := fun h => ho (hp'.dvd_of_dvd_pow h)
    apply hp'.pow_dvd_of_dvd_mul_left _ hfour
    rw [show (2 : ℤ) ^ 2 * generatorPolynomial c a = label a ^ 2 - (1 - 4 * c) by
      unfold generatorPolynomial label
      ring]
    exact Int.modEq_iff_dvd.mp (ht.trans (hal.pow 2).symm)
  refine ⟨a, ha, ?_, ?_⟩
  · rw [← label_opposite, odd_label_iff hp' ho]
    intro h
    have h' := Int.ModEq.of_dvd (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero e)) h.symm
    rw [Int.modEq_iff_dvd, show a - (1 - a) = label a by unfold label; ring] at h'
    exact hd h'
  · intro b
    rw [← label_opposite, odd_label_iff hp' ho, odd_label_iff hp' ho]
    exact roots_at_prime_power hp' _ ha hd b

end OddLevel

section SplitLevel

/-- A cyclic subgroup generated by (a,b) has full order when the parameter
map is injective. Stability under the first idempotent of the split order
already forces it to be a full coordinate factor. This applies to the local
rings ℤ/p^eℤ even when p is two. -/
theorem stable_cyclic_factor {R : Type*} [CommRing R] [Finite R] [IsLocalRing R]
    (a b : R) (hfull : Function.Injective (fun u : R => (u * a, u * b)))
    (hstable : (a, (0 : R)) ∈ Set.range (fun u : R => (u * a, u * b))) :
    Set.range (fun u : R => (u * a, u * b)) = Set.range (fun u : R => (u, (0 : R))) ∨
    Set.range (fun u : R => (u * a, u * b)) = Set.range (fun u : R => ((0 : R), u)) := by
  obtain ⟨t, ht⟩ := hstable
  obtain ⟨hta, htb⟩ := Prod.mk.inj ht
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show t + (1 - t) = 1 by ring) with h | h
  · have hb : b = 0 := h.mul_left_cancel (htb.trans (mul_zero t).symm)
    have hi : Function.Injective (fun u : R => u * a) := by
      intro u v huv
      exact hfull (Prod.ext huv (by simp [hb]))
    left
    apply Set.ext
    intro z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u * a, by simp [hb]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := Finite.surjective_of_injective hi u
      exact ⟨v, Prod.ext hv (by simp [hb])⟩
  · have ha : a = 0 := h.mul_left_cancel (by rw [sub_mul, one_mul, hta, sub_self, mul_zero])
    have hi : Function.Injective (fun u : R => u * b) := by
      intro u v huv
      exact hfull (Prod.ext (by simp [ha]) huv)
    right
    apply Set.ext
    intro z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u * b, by simp [ha]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := Finite.surjective_of_injective hi u
      exact ⟨v, Prod.ext (by simp [ha]) hv⟩

end SplitLevel

section InertPrime

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [CharP K ℓ] [Algebra (ZMod ℓ) K]

/-- A root of a nonsquare from the residue field has the other root as its
Frobenius conjugate. In particular its two possible tangents are distinct. -/
theorem inert_differential {δ : ZMod ℓ} (hδ : ¬IsSquare δ) {t : K}
    (ht : t ^ 2 = algebraMap (ZMod ℓ) K δ) :
    t ≠ 0 ∧ t ^ ℓ = -t ∧ t ≠ -t := by
  have hsq : (t ^ ℓ) ^ 2 = t ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ht, ← map_pow, ZMod.pow_card]
  have hne : t ^ ℓ ≠ t := by
    intro h
    have hmem := (Subfield.mem_bot_iff_pow_eq_self K ℓ).mpr h
    rw [Subfield.bot_eq_of_zmod_algebra ℓ, RingHom.mem_fieldRange] at hmem
    obtain ⟨u, hu⟩ := hmem
    apply hδ
    refine ⟨u, (algebraMap (ZMod ℓ) K).injective ?_⟩
    rw [map_mul, hu, ← ht, sq]
  have he := (eq_or_eq_neg_of_sq_eq_sq _ _ hsq).resolve_left hne
  have hdiff : t ≠ -t := fun h => hne (he.trans h.symm)
  exact ⟨fun h => hdiff (by rw [h, neg_zero]), he, hdiff⟩

/-- Dividing two nonzero trace-zero elements gives a unique prime-field unit. -/
theorem inert_coordinate {t ρ : K} (ht : t ≠ 0) (hρ : ρ ≠ 0)
    (htF : t ^ ℓ = -t) (hρF : ρ ^ ℓ = -ρ) :
    ∃! a : (ZMod ℓ)ˣ, algebraMap (ZMod ℓ) K (a : ZMod ℓ) = t / ρ := by
  have hpow : (t / ρ) ^ ℓ = t / ρ := by rw [div_pow, htF, hρF, neg_div_neg_eq]
  have hmem := (Subfield.mem_bot_iff_pow_eq_self K ℓ).mpr hpow
  rw [Subfield.bot_eq_of_zmod_algebra ℓ, RingHom.mem_fieldRange] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hn : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact div_ne_zero ht hρ ha.symm
  refine ⟨Units.mk0 a hn, ha, ?_⟩
  intro b hb
  exact Units.ext ((algebraMap (ZMod ℓ) K).injective (hb.trans ha.symm))

/-- The residual ambiguity from the pair of conjugate embeddings contributes
exactly one member for a fixed tangent. Here X already consists of orbits
under conjugation by units, and Y consists of unordered pairs of these. -/
theorem select_tangent {X Y : Type*} {F : Type*} [AddCommGroup F]
    (q : X → Y) (conj : X → X) (tag : X → F) (t : F) (ht : t ≠ -t)
    (hq : Function.Surjective q)
    (hpair : ∀ x y, q x = q y ↔ x = y ∨ x = conj y)
    (hsign : ∀ x, tag (conj x) = -tag x) (hcover : ∀ x, tag x = t ∨ tag x = -t) :
    Function.Bijective (fun x : {x // tag x = t} => q x.val) := by
  constructor
  · intro x y he
    rcases (hpair _ _).mp he with h | h
    · exact Subtype.ext h
    · exfalso
      apply ht
      calc
        t = tag x.val := x.property.symm
        _ = tag (conj y.val) := congrArg tag h
        _ = -t := by rw [hsign, y.property]
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    rcases hcover x with h | h
    · exact ⟨⟨x, h⟩, rfl⟩
    · exact ⟨⟨conj x, by rw [hsign, h, neg_neg]⟩, (hpair _ _).mpr (Or.inr rfl)⟩

/-- Restrict the correspondence with unordered pairs to one tangent, then
to one specified level label. The indexing on the right can therefore
use the class group for the indicated level ideal. No constancy of the
level label on a conjugate pair is imposed. -/
noncomputable def orientedIndex {X Y I L F : Type*} [AddCommGroup F]
    (q : X → Y) (conj : X → X) (tag : X → F × L) (t : F) (ht : t ≠ -t)
    (hq : Function.Surjective q)
    (hpair : ∀ x y, q x = q y ↔ x = y ∨ x = conj y)
    (hsign : ∀ x, (tag (conj x)).1 = -(tag x).1)
    (hcover : ∀ x, (tag x).1 = t ∨ (tag x).1 = -t)
    (level : Y → L) (hl : ∀ x, (tag x).1 = t → level (q x) = (tag x).2)
    (b : L) (classes : I ≃ {y : Y // level y = b}) :
    I ≃ {x : X // tag x = (t, b)} := by
  let proj : {x : X // tag x = (t, b)} → {y : Y // level y = b} :=
    fun x => ⟨q x.val, (hl x.val (congrArg Prod.fst x.property)).trans
      (congrArg Prod.snd x.property)⟩
  have he := select_tangent q conj (fun x => (tag x).1) t ht hq hpair hsign hcover
  refine classes.trans (Equiv.ofBijective proj ?_).symm
  constructor
  · intro x y h
    have hx : (tag x.val).1 = t := congrArg Prod.fst x.property
    have hy : (tag y.val).1 = t := congrArg Prod.fst y.property
    have hxy := @he.1 ⟨x.val, hx⟩ ⟨y.val, hy⟩ (congrArg Subtype.val h)
    have heq := congrArg Subtype.val hxy
    exact Subtype.ext heq
  · intro y
    obtain ⟨x, hx⟩ := he.2 y.val
    change q x.val = y.val at hx
    have hb : (tag x.val).2 = b := by rw [← hl x.val x.property, hx, y.property]
    exact ⟨⟨x.val, Prod.ext x.property hb⟩, Subtype.ext hx⟩

end InertPrime

section IntegralOrder

/-- The integral generator satisfies θ² = θ − c, with discriminant 1 − 4c. -/
abbrev CMOrder (c : ℤ) := QuadraticAlgebra ℤ (-c) 1

variable {c : ℤ}

theorem order_norm_identity (z : CMOrder c) :
    4 * z.norm = (2 * z.re + z.im) ^ 2 + (4 * c - 1) * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private theorem small_norm_real (hc : 1 - 4 * c < -4) (z : CMOrder c)
    (hz : z.norm ≤ 1) : z.im = 0 := by
  by_contra h
  have him : 1 ≤ z.im ^ 2 := by
    have := sq_pos_of_ne_zero h
    omega
  have hlow := mul_le_mul_of_nonneg_left him (show 0 ≤ 4 * c - 1 by omega)
  have hn := order_norm_identity z
  nlinarith [sq_nonneg (2 * z.re + z.im)]

/-- Exactly two units when the odd discriminant is below −4. -/
theorem order_unit_card (hc : 1 - 4 * c < -4) : Nat.card (CMOrder c)ˣ = 2 := by
  apply Nat.card_eq_two_iff.mpr
  refine ⟨1, -1, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun u : (CMOrder c)ˣ => (u.val).re) h
    change (1 : ℤ) = -1 at h'
    norm_num at h'
  · apply Set.eq_univ_of_forall
    intro u
    let z : CMOrder c := u.val
    have hu : IsUnit z.norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit
    have hn := Int.isUnit_iff.mp hu
    have hi : z.im = 0 := small_norm_real hc z (by omega)
    have hsq : z.re ^ 2 = 1 := by
      have he := order_norm_identity z
      rw [hi] at he
      rcases hn with h | h <;> nlinarith [sq_nonneg z.re]
    rcases eq_or_eq_neg_of_sq_eq_sq z.re 1 (by rw [hsq, one_pow]) with hr | hr
    · exact Or.inl (Units.ext (QuadraticAlgebra.ext hr hi))
    · apply Or.inr
      apply Units.ext
      exact QuadraticAlgebra.ext hr (by change z.im = -0; rw [neg_zero, hi])

/-- If the geometric centralizer identifies the stabilizer with the image
of the embedded order units, its cardinality is two. -/
theorem stabilizer_card_of_centralizer {H X : Type*} [Group H] [MulAction H X]
    (hc : 1 - 4 * c < -4) (x : X) (f : (CMOrder c)ˣ → H)
    (hf : Function.Injective f) (hcent : ∀ g : H, g • x = x ↔ g ∈ Set.range f) :
    Nat.card (MulAction.stabilizer H x) = 2 := by
  have he : (↑(MulAction.stabilizer H x) : Set H) = Set.range f := by
    exact Set.ext hcent
  change Nat.card (↑(MulAction.stabilizer H x) : Set H) = 2
  rw [he, Nat.card_range_of_injective hf, order_unit_card hc]

variable {R : Type*} [Ring R] [CharZero R]

/-- A unital algebra map of the imaginary order into a characteristic-zero
ring has zero kernel, even for a noncommutative target. -/
theorem order_hom_injective (hc : 1 - 4 * c < -4) (f : CMOrder c →ₐ[ℤ] R) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  have hn : z.norm = 0 := by
    have h := congrArg f (QuadraticAlgebra.algebraMap_norm_eq_mul_star z)
    rw [f.commutes, map_mul, hz, zero_mul] at h
    exact (Int.cast_eq_zero (α := R)).mp h
  have hi := small_norm_real hc z (by omega)
  have he := order_norm_identity z
  rw [hi, hn] at he
  have hr : z.re = 0 := by nlinarith
  exact QuadraticAlgebra.ext (by simpa using hr) (by simpa using hi)

variable [IsDomain R]

theorem trace_zero_relation (c : ℤ) (y : R) :
    (2 * y - 1) ^ 2 = ((1 - 4 * c : ℤ) : R) ↔
      y * y = (-c) • (1 : R) + (1 : ℤ) • y := by
  have h : (2 * y - 1) ^ 2 - ((1 - 4 * c : ℤ) : R) =
      4 * (y * y - ((-c) • (1 : R) + (1 : ℤ) • y)) := by
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, mul_one, one_mul]
    noncomm_ring
  rw [← sub_eq_zero, h, mul_eq_zero]
  simp [show (4 : R) ≠ 0 by norm_num, sub_eq_zero]

/-- The exact integral embedding dictionary. For a trace-zero element of
square Δ = 1 − 4c, the integral half-generator is the only extra condition.
The target may be a noncommutative order. -/
theorem integral_embedding_iff (hc : 1 - 4 * c < -4) (x : R) :
    (x ^ 2 = ((1 - 4 * c : ℤ) : R) ∧ ∃ y : R, x = 2 * y - 1) ↔
    ∃! f : CMOrder c →ₐ[ℤ] R, Function.Injective f ∧ 2 * f QuadraticAlgebra.omega - 1 = x := by
  constructor
  · rintro ⟨hx, y, rfl⟩
    let f : CMOrder c →ₐ[ℤ] R :=
      QuadraticAlgebra.lift ⟨y, (trace_zero_relation c y).mp hx⟩
    have hf : f QuadraticAlgebra.omega = y := by
      simp [f, QuadraticAlgebra.lift_apply_apply]
    refine ⟨f, ⟨order_hom_injective hc f, by rw [hf]⟩, ?_⟩
    rintro g ⟨_, hg⟩
    apply QuadraticAlgebra.algHom_ext
    rw [hf]
    exact mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) (sub_left_inj.mp hg)
  · rintro ⟨f, ⟨_, hx⟩, _⟩
    rw [← hx]
    refine ⟨(trace_zero_relation c _).mpr ?_, _, rfl⟩
    exact (QuadraticAlgebra.lift.symm f).property

end IntegralOrder

section MatrixReduction

/-- At a prime dividing the norm exactly once, the reduction of a trace-zero
two-by-two matrix gives a nonzero square-zero map on the torsion plane.
The residue map may, for instance, be reduction of a local integral order
in matrix coordinates. -/
theorem reduced_nilpotent {R : Type*} [CommRing R] {r : ℕ} [Fact r.Prime]
    (π : R) (red : R →+* ZMod r) (hker : ∀ a, red a = 0 ↔ π ∣ a)
    (A : Matrix (Fin 2) (Fin 2) R) (htr : A.trace = 0)
    (hd : π ∣ A.det) (hord : ¬π ^ 2 ∣ A.det) :
    let x := Matrix.toLin' (red.mapMatrix A)
    (∀ v, x (x v) = 0) ∧ ∃ v, x v ≠ 0 := by
  let B := red.mapMatrix A
  have hbtr : B.trace = 0 := by
    rw [Matrix.trace_fin_two]
    change red (A 0 0) + red (A 1 1) = 0
    rw [← map_add, ← Matrix.trace_fin_two, htr, map_zero]
  have hbdet : B.det = 0 := by
    rw [← RingHom.map_det]
    exact (hker _).mpr hd
  have hsq : B * B = 0 := by
    have he := Matrix.aeval_self_charpoly B
    rw [Matrix.charpoly_fin_two, hbtr, hbdet] at he
    simpa [sq] using he
  have hne : B ≠ 0 := by
    intro h
    have he (i j : Fin 2) : π ∣ A i j := by
      apply (hker _).mp
      change B i j = 0
      rw [h]
      rfl
    apply hord
    rw [sq, Matrix.det_fin_two]
    exact dvd_sub (mul_dvd_mul (he 0 0) (he 1 1)) (mul_dvd_mul (he 0 1) (he 1 0))
  constructor
  · intro v
    change Matrix.toLin' B (Matrix.toLin' B v) = 0
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hsq]
    simp
  · by_contra! h
    apply hne
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact LinearMap.ext h

end MatrixReduction

section Pairing

variable {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A vector outside the kernel and its image span the torsion plane. -/
theorem nilpotent_coordinates (hdim : Module.finrank K V = 2)
    {x : V →ₗ[K] V} (hnil : ∀ v, x (x v) = 0) {v : V} (hv : x v ≠ 0) (w : V) :
    ∃ a b : K, a • v + b • x v = w := by
  have hli : LinearIndependent K ![v, x v] := by
    rw [linearIndependent_fin2]
    refine ⟨hv, ?_⟩
    intro a h
    change a • x v = v at h
    have h' := congrArg x h
    rw [map_smul, hnil, smul_zero] at h'
    exact hv h'.symm
  have hsp := hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim])
  have hr : Set.range ![v, x v] = ({v, x v} : Set V) := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [hr] at hsp
  apply Submodule.mem_span_pair.mp
  rw [hsp]
  exact Submodule.mem_top

/-- The exponent of the Weil pairing is nonzero on the indicated basis. -/
theorem exponent_ne_zero (hdim : Module.finrank K V = 2)
    {B : LinearMap.BilinForm K V} (halt : B.IsAlt) (hnd : B.Nondegenerate)
    {x : V →ₗ[K] V} (hnil : ∀ v, x (x v) = 0) {v : V} (hv : x v ≠ 0) :
    B v (x v) ≠ 0 := by
  intro h
  have hz : v = 0 := by
    apply hnd.1
    intro w
    obtain ⟨a, b, rfl⟩ := nilpotent_coordinates hdim hnil hv w
    rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
      halt.self_eq_zero, h, mul_zero, mul_zero, add_zero]
  exact hv (by rw [hz, map_zero])

/-- Change of auxiliary vector multiplies the pairing exponent by a nonzero square. -/
theorem exponent_square_change (hdim : Module.finrank K V = 2)
    {B : LinearMap.BilinForm K V} (halt : B.IsAlt)
    {x : V →ₗ[K] V} (hnil : ∀ v, x (x v) = 0)
    {v w : V} (hv : x v ≠ 0) (hw : x w ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ B w (x w) = a ^ 2 * B v (x v) := by
  obtain ⟨a, b, rfl⟩ := nilpotent_coordinates hdim hnil hv w
  have hx : x (a • v + b • x v) = a • x v := by
    rw [map_add, map_smul, map_smul, hnil, smul_zero, add_zero]
  refine ⟨a, ?_, ?_⟩
  · intro ha
    exact hw (by rw [hx, ha, zero_smul])
  · rw [hx, LinearMap.BilinForm.smul_right, map_add, LinearMap.add_apply,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left, halt.self_eq_zero]
    ring

variable [Fintype K] [DecidableEq K]

/-- On the prime field this is the Legendre symbol of the pairing exponent. -/
noncomputable def localSign (B : LinearMap.BilinForm K V) (x : V →ₗ[K] V) (v : V) : ℤ :=
  quadraticChar K (B v (x v))

theorem localSign_independent (hdim : Module.finrank K V = 2)
    {B : LinearMap.BilinForm K V} (halt : B.IsAlt)
    {x : V →ₗ[K] V} (hnil : ∀ v, x (x v) = 0)
    {v w : V} (hv : x v ≠ 0) (hw : x w ≠ 0) :
    localSign B x w = localSign B x v := by
  obtain ⟨a, ha, he⟩ := exponent_square_change hdim halt hnil hv hw
  unfold localSign
  rw [he, map_mul, map_pow, quadraticChar_sq_one ha, one_mul]

theorem localSign_sq (hdim : Module.finrank K V = 2)
    {B : LinearMap.BilinForm K V} (halt : B.IsAlt) (hnd : B.Nondegenerate)
    {x : V →ₗ[K] V} (hnil : ∀ v, x (x v) = 0) {v : V} (hv : x v ≠ 0) :
    localSign B x v ^ 2 = 1 :=
  quadraticChar_sq_one (exponent_ne_zero hdim halt hnd hnil hv)

theorem localSign_scale (B : LinearMap.BilinForm K V) (x : V →ₗ[K] V) (v : V) (u : K) :
    localSign B (u • x) v = quadraticChar K u * localSign B x v := by
  unfold localSign
  rw [LinearMap.smul_apply, LinearMap.BilinForm.smul_right, map_mul]

/-- The multiplier of a similitude determines the change of sign, for
arbitrary auxiliary vectors in the source and target. -/
theorem localSign_transport (hdim : Module.finrank K W = 2)
    {B : LinearMap.BilinForm K V} {B' : LinearMap.BilinForm K W} (halt : B'.IsAlt)
    {x : V →ₗ[K] V} {y : W →ₗ[K] W} (hnil : ∀ w, y (y w) = 0)
    (f : V ≃ₗ[K] W) (hxy : ∀ v, y (f v) = f (x v))
    (d : K) (hsim : ∀ v z, B' (f v) (f z) = d * B v z)
    {v : V} {w : W} (hv : x v ≠ 0) (hw : y w ≠ 0) :
    localSign B' y w = quadraticChar K d * localSign B x v := by
  have hf : y (f v) ≠ 0 := by rw [hxy, map_ne_zero_iff f f.injective]; exact hv
  rw [localSign_independent hdim halt hnil hf hw]
  unfold localSign
  rw [hxy, hsim, map_mul]

end Pairing

section TorsionData

/-- Coordinates in a basis of the two-dimensional torsion space at a prime.
The alternating form is the Weil pairing exponent. -/
abbrev Plane (r : ℕ) := Fin 2 → ZMod r

structure TorsionData (r : ℕ) [Fact r.Prime] where
  B : LinearMap.BilinForm (ZMod r) (Plane r)
  alt : B.IsAlt
  nd : B.Nondegenerate
  x : Plane r →ₗ[ZMod r] Plane r
  nil : ∀ v, x (x v) = 0
  v : Plane r
  outside : x v ≠ 0

variable {r : ℕ} [Fact r.Prime]

noncomputable def TorsionData.sign (A : TorsionData r) : ℤ :=
  localSign A.B A.x A.v

theorem plane_dimension (r : ℕ) [Fact r.Prime] : Module.finrank (ZMod r) (Plane r) = 2 := by
  simp [Plane]

theorem TorsionData.sign_sq (A : TorsionData r) : A.sign ^ 2 = 1 :=
  localSign_sq (plane_dimension r) A.alt A.nd A.nil A.outside

/-- The data on torsion supplied by a prime-to-r isogeny of degree d. -/
structure Transport (A B : TorsionData r) (d : ℤ) where
  f : Plane r ≃ₗ[ZMod r] Plane r
  intertwines : ∀ v, B.x (f v) = f (A.x v)
  similitude : ∀ v w, B.B (f v) (f w) = (d : ZMod r) * A.B v w

theorem Transport.target_sign {A B : TorsionData r} {d : ℤ} (T : Transport A B d) :
    B.sign = legendreSym r d * A.sign :=
  localSign_transport (plane_dimension r) B.alt B.nil T.f T.intertwines
    (d : ZMod r) T.similitude A.outside B.outside

/-- For the inclusion of an integral ideal into the full ring, the source
is the ideal class and the target is the trivial class. -/
theorem Transport.source_sign {A B : TorsionData r} {d : ℤ} (T : Transport A B d) :
    A.sign = B.sign * legendreSym r d := by
  calc
    A.sign = B.sign ^ 2 * A.sign := by rw [B.sign_sq, one_mul]
    _ = B.sign * (legendreSym r d * A.sign) * A.sign := by rw [← T.target_sign, sq]
    _ = B.sign * legendreSym r d * A.sign ^ 2 := by ring
    _ = _ := by rw [A.sign_sq, mul_one]

end TorsionData

section Orbits

open scoped Classical
open MulAction

/-- Geometric orbits of the finite group on the chosen norm shell. -/
abbrev ShellOrbits (H X : Type*) [Group H] [MulAction H X] :=
  orbitRel.Quotient H X

variable {X M : Type*} [Fintype X]
    [AddCommMonoid M]

/-- Translate invariant summation into a sum over actual orbits. A pair of
central units stabilizes each embedding. The ambient group size may vary. -/
theorem shell_sum (H : Type*) [Group H] [MulAction H X] [Fintype H]
    (f : X → M) (hinv : ∀ g : H, ∀ x, f (g • x) = f x)
    (hstab : ∀ x : X, Nat.card (stabilizer H x) = 2) :
    ∑ x, f x = (Fintype.card H / 2) • ∑ o : ShellOrbits H X, f o.out := by
  let cl : X → ShellOrbits H X := fun x => Quotient.mk'' x
  rw [← Fintype.sum_fiberwise cl f, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro o _
  have hmem : ∀ x : X, cl x = o ↔ x ∈ orbit H o.out := by
    intro x
    rw [← orbitRel_apply, ← Quotient.eq'', Quotient.out_eq']
  have hconst (x : {z : X // cl z = o}) : f x.val = f o.out := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp ((hmem x.val).mp x.property)
    rw [← hg, hinv]
  have hcard : Fintype.card {z : X // cl z = o} = Fintype.card H / 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hmem)]
    have hs : Fintype.card (stabilizer H o.out) = 2 := by
      rw [← Nat.card_eq_fintype_card, hstab]
    have he := card_orbit_mul_card_stabilizer_eq_card_group H o.out
    rw [hs] at he
    rw [← he, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, hcard]

/-- The factor in the ternary theta series clears orbit sizes inside an
arbitrary additive commutative monoid. No cancellation of powers of two
in the target is required. -/
theorem clear_shell_sum (H : Type*) [Group H] [MulAction H X] [Fintype H]
    (f : X → M) (hinv : ∀ g : H, ∀ x, f (g • x) = f x)
    (hstab : ∀ x : X, Nat.card (stabilizer H x) = 2)
    (c : ℕ) (hc : Fintype.card H / 2 ∣ c) :
    (2 * c / Fintype.card H) • (∑ x, f x) =
      c • ∑ o : ShellOrbits H X, f o.out := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    have : IsEmpty (ShellOrbits H X) := ⟨fun o => he.false o.out⟩
    simp
  | inr he =>
    obtain ⟨x⟩ := he
    have hs : Fintype.card (stabilizer H x) = 2 := by
      rw [← Nat.card_eq_fintype_card, hstab]
    have hd : 2 ∣ Fintype.card H := by
      rw [← card_orbit_mul_card_stabilizer_eq_card_group H x, hs]
      exact dvd_mul_left _ _
    have heq : 2 * c / Fintype.card H = c / (Fintype.card H / 2) := by
      calc
        _ = 2 * c / (2 * (Fintype.card H / 2)) := by rw [Nat.mul_div_cancel' hd]
        _ = _ := Nat.mul_div_mul_left _ _ (by decide : 0 < 2)
    rw [shell_sum H f hinv hstab, heq, ← mul_nsmul, Nat.mul_div_cancel' hc]

end Orbits

section OrbitFamilies

open scoped Classical

variable {S U G R : Type*} [Fintype S] [Fintype U]
    [AddCommGroup G] [CommRing R]
    (H X : S → Type*) [∀ s, Group (H s)] [∀ s, Fintype (H s)]
    [∀ s, Fintype (X s)] [∀ s, MulAction (H s) (X s)]

/-- A common clearing integer for all the supersingular pairs. -/
noncomputable def clearingFactor : ℕ :=
  Finset.univ.lcm (fun s : S => Fintype.card (H s) / 2)

omit [∀ s, Group (H s)] in
theorem clearingFactor_dvd_six
    (h : ∀ s, Fintype.card (H s) = 2 ∨ Fintype.card (H s) = 4 ∨ Fintype.card (H s) = 6) :
    clearingFactor H ∣ 6 := by
  apply Finset.lcm_dvd
  intro s _
  rcases h s with h | h | h <;> rw [h] <;> decide

abbrev AllOrbits := (s : S) × ShellOrbits (H s) (X s)

noncomputable def orbitLabel (β : (s : S) → X s → U) (o : AllOrbits H X) : U :=
  β o.1 o.2.out

noncomputable def orbitValue (ω : (s : S) → X s → ℤ) (P : S → G) (o : AllOrbits H X) : G :=
  ω o.1 o.2.out • P o.1

abbrev OrientedOrbits (β : (s : S) → X s → U) (u : U) :=
  {o : AllOrbits H X // orbitLabel H X β o = u}

/-- One signed sum in the finite group for each orientation. -/
noncomputable def orientedSum (β : (s : S) → X s → U)
    (ω : (s : S) → X s → ℤ) (P : S → G) (u : U) : G :=
  ∑ o : OrientedOrbits H X β u, orbitValue H X ω P o.val

/-- Arbitrary orientation weights may be applied after summing in each
fiber and mapping to the coefficient ring. -/
theorem fiber_transform {O : Type*} [Fintype O] (b : O → U) (v : O → G)
    (φ : G →+ R) (ψ : U → R) :
    ∑ o, ψ (b o) * φ (v o) = ∑ u, ψ u * φ (∑ o : {o // b o = u}, v o.val) := by
  rw [← Fintype.sum_fiberwise b (fun o => ψ (b o) * φ (v o))]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro o _
  rw [o.property]

/-- The squarefree coefficient identity in a commutative ring, in particular
a quotient modulo a chosen precision. The lift hypothesis is only the equality
between the integer coefficient and the projected point in that ring. -/
theorem coefficient_eq_orientation_transform
    (β : (s : S) → X s → U) (ω : (s : S) → X s → ℤ)
    (hβ : ∀ s (g : H s) x, β s (g • x) = β s x)
    (hω : ∀ s (g : H s) x, ω s (g • x) = ω s x)
    (hstab : ∀ s (x : X s), Nat.card (MulAction.stabilizer (H s) x) = 2)
    (P : S → G) (φ : G →+ R) (ψ : U → R)
    (b : S → ℤ) (hb : ∀ s, (b s : R) = φ (P s)) :
    (∑ s, (2 * clearingFactor H / Fintype.card (H s)) •
      ∑ x : X s, (b s : R) * (ω s x : R) * ψ (β s x)) =
    clearingFactor H • ∑ u, ψ u * φ (orientedSum H X β ω P u) := by
  let f (s : S) (x : X s) := (b s : R) * (ω s x : R) * ψ (β s x)
  have hi (s : S) (g : H s) (x : X s) : f s (g • x) = f s x := by
    unfold f
    rw [hω, hβ]
  have hc (s : S) : Fintype.card (H s) / 2 ∣ clearingFactor H :=
    Finset.dvd_lcm (f := fun s => Fintype.card (H s) / 2) (Finset.mem_univ s)
  calc
    _ = ∑ s, clearingFactor H • ∑ o : ShellOrbits (H s) (X s), f s o.out := by
          exact Finset.sum_congr rfl (fun s _ =>
            clear_shell_sum (H s) (f s) (hi s) (hstab s) _ (hc s))
    _ = clearingFactor H •
          ∑ o : AllOrbits H X, ψ (orbitLabel H X β o) * φ (orbitValue H X ω P o) := by
          rw [Finset.sum_nsmul, Fintype.sum_sigma]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro s _
          refine Finset.sum_congr rfl ?_
          intro o _
          dsimp [f, orbitLabel, orbitValue]
          rw [hb, map_zsmul, zsmul_eq_mul]
          ring
    _ = _ := by
          rw [fiber_transform (orbitLabel H X β) (orbitValue H X ω P) φ ψ]
          rfl

end OrbitFamilies

section GenusSum

open scoped Classical

variable {S U G A I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup G] [AddCommGroup A]
    (H X : S → Type*) [∀ s, Group (H s)]
    [∀ s, MulAction (H s) (X s)]
    (r : J → ℕ) [∀ j, Fact (r j).Prime]
    (T : ∀ s, X s → ∀ j, TorsionData (r j))

/-- Local signs computed on the shell, multiplied over the primes dividing D. -/
noncomputable def genusWeight (s : S) (x : X s) : ℤ := ∏ j, (T s x j).sign

theorem genusWeight_sq (s : S) (x : X s) : genusWeight X r T s x ^ 2 = 1 := by
  unfold genusWeight
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun _ _ => TorsionData.sign_sq _)

/-- Unit conjugation acts by degree-one isomorphisms on torsion. -/
theorem genusWeight_invariant
    (h : ∀ s (g : H s) x j, Transport (T s x j) (T s (g • x) j) 1)
    (s : S) (g : H s) (x : X s) :
    genusWeight X r T s (g • x) = genusWeight X r T s x := by
  apply Finset.prod_congr rfl
  intro j _
  rw [(h s g x j).target_sign, legendreSym.at_one, one_mul]

/-- The geometric inputs are the bijection with classes, compatibility
of points with reduction, and the degree similitudes from ideal isogenies.
The weights on the left are constructed from torsion, without assuming
that they coincide with the class character. -/
theorem oriented_sum_eq_genus_reduction [Fintype S] [∀ s, Fintype (X s)]
    (β : (s : S) → X s → U) (P : S → G) (u : U)
    (e : I ≃ OrientedOrbits H X β u) (i₀ : I) (degree : I → ℤ)
    (transport : ∀ i j, Transport
      (T (e i).val.1 (e i).val.2.out j) (T (e i₀).val.1 (e i₀).val.2.out j) (degree i))
    (Y : I → A) (red : A →+ G) (hred : ∀ i, P (e i).val.1 = red (Y i)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      orientedSum H X β (genusWeight X r T) P u =
        ε • red (∑ i, (∏ j, legendreSym (r j) (degree i)) • Y i) := by
  let ε := genusWeight X r T (e i₀).val.1 (e i₀).val.2.out
  have he : ε ^ 2 = 1 := genusWeight_sq X r T _ _
  refine ⟨ε, eq_or_eq_neg_of_sq_eq_sq ε 1 (by rw [he, one_pow]), ?_⟩
  have hw (i : I) : genusWeight X r T (e i).val.1 (e i).val.2.out =
      ε * ∏ j, legendreSym (r j) (degree i) := by
    unfold ε genusWeight
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => (transport i j).source_sign)
  unfold orientedSum
  rw [← Equiv.sum_comp e, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold orbitValue
  rw [hw, hred, map_zsmul, mul_smul]

end GenusSum

#print axioms dyadic_orientations
#print axioms dyadic_square_iff
#print axioms odd_orientations
#print axioms stable_cyclic_factor
#print axioms inert_differential
#print axioms inert_coordinate
#print axioms select_tangent
#print axioms orientedIndex
#print axioms integral_embedding_iff
#print axioms order_unit_card
#print axioms stabilizer_card_of_centralizer
#print axioms reduced_nilpotent
#print axioms localSign_independent
#print axioms localSign_transport
#print axioms genusWeight_invariant
#print axioms oriented_sum_eq_genus_reduction
#print axioms clearingFactor_dvd_six
#print axioms coefficient_eq_orientation_transform

end PrimeTwists.Orientations

