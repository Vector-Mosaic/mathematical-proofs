module

public import PrimeTwists.Orientations
public import PrimeTwists.OrientedTransfer

@[expose] public section

/-!
# The orientation group from its local moduli

Only the projections at primes dividing the level and at the inert prime
are used. At a positive dyadic level exponent e the modulus is 2^(e+1).
Independent flips are constructed in the ambient product of unit groups.
-/

namespace PrimeTwists.OrientationCube

open Orientations

variable {k : ℕ} (m : Fin k → ℕ)

/-- The full ambient unit group, before restricting to the two local choices. -/
abbrev U := ∀ i, (ZMod (m i))ˣ

theorem finite (_hm : ∀ i, 2 < m i) : Finite (U m) := by infer_instance

/-- Negation has no fixed point on the units modulo any integer above two. -/
theorem opposite_ne {n : ℕ} (hn : 2 < n) (x : (ZMod n)ˣ) : -x ≠ x := by
  intro h
  have ho : (-1 : (ZMod n)ˣ) = 1 := by
    apply mul_right_cancel (b := x)
    simpa using h
  have he : -(1 : ZMod n) = 1 := congrArg Units.val ho
  have hd : (n : ℤ) ∣ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_ofNat, ← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp he
  have hd' : n ∣ 2 := by exact_mod_cast hd
  exact (not_le.mpr hn) (Nat.le_of_dvd (by decide) hd')

/-- The sign involution in precisely one coordinate. -/
def flip (i : Fin k) : U m := fun j => if i = j then -1 else 1

theorem involutions (i : Fin k) : flip m i ^ 2 = 1 := by
  funext j
  rw [Pi.pow_apply, Pi.one_apply]
  unfold flip
  split <;> simp

theorem flip_ne_one (hm : ∀ i, 2 < m i) (i : Fin k) : flip m i ≠ 1 := by
  intro h
  apply opposite_ne (hm i) 1
  simpa [flip] using congrFun h i

/-- Every other flip belongs to the kernel of projection to coordinate i. -/
theorem independent (hm : ∀ i, 2 < m i) (i : Fin k) :
    flip m i ∉ Subgroup.closure (flip m '' {j | j ≠ i}) := by
  let p := Pi.evalMonoidHom (fun j => (ZMod (m j))ˣ) i
  have hker : Subgroup.closure (flip m '' {j | j ≠ i}) ≤ p.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    change flip m j i = 1
    exact ite_eq_right hj
  intro h
  have hi : flip m i i = 1 := hker h
  exact opposite_ne (hm i) 1 (by simpa [flip] using hi)

/-- Choose one of the two opposite units at each coordinate. -/
def coord (z : U m) (β : Labels k) : U m := fun i => if β i then -z i else z i

theorem coord_injective (hm : ∀ i, 2 < m i) (z : U m) :
    Function.Injective (coord m z) := by
  intro β γ h
  funext i
  have he := congrFun h i
  cases hb : β i <;> cases hg : γ i <;> simp [coord, hb, hg] at he ⊢
  · exact opposite_ne (hm i) _ he.symm
  · exact opposite_ne (hm i) _ he

theorem mem_range (z x : U m) :
    x ∈ Set.range (coord m z) ↔ ∀ i, x i = z i ∨ x i = -z i := by
  classical
  constructor
  · rintro ⟨β, rfl⟩ i
    cases h : β i <;> simp [coord, h]
  · intro h
    refine ⟨fun i => decide (x i = -z i), ?_⟩
    funext i
    by_cases he : x i = -z i
    · simp [coord, he]
    · simpa [coord, he] using ((h i).resolve_right he).symm

/-- In the product of selected flips all terms away from coordinate i
disappear under projection. -/
theorem flip_product (β₀ β : Labels k) (i : Fin k) :
    (∏ j, if β j = β₀ j then 1 else flip m j) i =
      if β i = β₀ i then 1 else -1 := by
  let p := Pi.evalMonoidHom (fun j => (ZMod (m j))ˣ) i
  change p (∏ j, if β j = β₀ j then 1 else flip m j) = _
  rw [map_prod, Finset.prod_eq_single i]
  · by_cases h : β i = β₀ i <;> simp [p, flip, h]
  · intro j _ hji
    by_cases h : β j = β₀ j <;> simp [p, flip, h, hji]
  · simp

/-- The orbit relation is valid based at any chosen label. -/
theorem seed_orbit (z : U m) (β₀ β : Labels k) :
    coord m z β = coord m z β₀ * ∏ i, if β i = β₀ i then 1 else flip m i := by
  funext i
  rw [Pi.mul_apply, flip_product]
  cases hb : β i <;> cases hg : β₀ i <;> simp [coord, hb, hg]

/-- A local condition cuts out exactly the two opposite units. -/
def OppositeChoices {n : ℕ} (P : (ZMod n)ˣ → Prop) : Prop :=
  ∃ z : (ZMod n)ˣ, ∀ x, P x ↔ x = z ∨ x = -z

/-- Independent local choices realize the entire product, and every
allowed tuple has a unique label. -/
theorem realize (hm : ∀ i, 2 < m i)
    (P : ∀ i, (ZMod (m i))ˣ → Prop) (h : ∀ i, OppositeChoices (P i)) :
    ∃ z : U m, ∀ x : U m, (∀ i, P i (x i)) ↔ ∃! β : Labels k, coord m z β = x := by
  unfold OppositeChoices at h
  choose z hz using h
  refine ⟨z, fun x => ?_⟩
  simp only [hz]
  rw [← mem_range]
  constructor
  · rintro ⟨β, rfl⟩
    exact ⟨β, rfl, fun γ hγ => coord_injective m hm z hγ⟩
  · rintro ⟨β, hβ, _⟩
    exact ⟨β, hβ⟩

/-- A given label system may choose its own base and ordering of the
two local possibilities. -/
theorem seed_orbit_of_opposite (b : Labels k → U m) (β₀ : Labels k)
    (hsame : ∀ β i, β i = β₀ i → b β i = b β₀ i)
    (hopp : ∀ β i, β i ≠ β₀ i → b β i = -b β₀ i) (β : Labels k) :
    b β = b β₀ * ∏ i, if β i = β₀ i then 1 else flip m i := by
  funext i
  rw [Pi.mul_apply, flip_product]
  by_cases h : β i = β₀ i
  · simp [h, hsame β i h]
  · simp [h, hopp β i h]

section Diagonal

variable {L : ℕ} (h : ∀ i, m i ∣ L)

/-- Restriction from the common modulus to every local unit coordinate.
Coprimality between the local moduli is unnecessary. -/
def diagonal : (ZMod L)ˣ →* U m :=
  MonoidHom.pi fun i => ZMod.unitsMap (h i)

theorem diagonal_apply (u : (ZMod L)ˣ) (i : Fin k) :
    diagonal m h u i = ZMod.unitsMap (h i) u := rfl

theorem diagonal_nat {n : ℕ} (hn : n.Coprime L) (i : Fin k) :
    diagonal m h (ZMod.unitOfCoprime n hn) i =
      ZMod.unitOfCoprime n (hn.of_dvd_right (h i)) := by
  apply Units.ext
  rw [diagonal_apply, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  exact ZMod.cast_natCast (h i) n

/-- Negative integers are allowed, in particular the multiplier −1. -/
theorem diagonal_int {n : ℤ} (hn : IsCoprime n (L : ℤ)) (i : Fin k) :
    (diagonal m h (ZMod.unitOfIsCoprime n hn) i : ZMod (m i)) = n := by
  rw [diagonal_apply, ZMod.unitsMap_val, ZMod.coe_unitOfIsCoprime]
  exact ZMod.cast_intCast (h i) n

theorem diagonal_mul {n : ℤ} (hn : IsCoprime n (L : ℤ)) (u : U m) (i : Fin k) :
    ((diagonal m h (ZMod.unitOfIsCoprime n hn) * u) i : ZMod (m i)) =
      (n : ZMod (m i)) * (u i : ZMod (m i)) := by
  rw [Pi.mul_apply, Units.val_mul, diagonal_int]

/-- Simultaneous scaling preserves the sign bits relative to a scaled base. -/
theorem coord_mul (y z : U m) (β : Labels k) :
    coord m (y * z) β = y * coord m z β := by
  funext i
  cases hb : β i <;> simp [coord, hb]

theorem diagonal_coord {n : ℤ} (hn : IsCoprime n (L : ℤ)) (z : U m)
    (β : Labels k) (i : Fin k) :
    (coord m (diagonal m h (ZMod.unitOfIsCoprime n hn) * z) β i : ZMod (m i)) =
      (n : ZMod (m i)) * (coord m z β i : ZMod (m i)) := by
  rw [coord_mul, diagonal_mul]

end Diagonal

section Level

/-- The local condition on the unit label. The polynomial modulus is
the subgroup order, which need not be the orientation modulus. -/
def LevelChoice (d : ℤ) (c : ℤ) {n : ℕ} (x : (ZMod n)ˣ) : Prop :=
  ∃ a : ℤ, d ∣ generatorPolynomial c a ∧ (label a : ZMod n) = (x : ZMod n)

/-- An integer prime to p remains a unit modulo every power of p. -/
theorem unit_at_power {p : ℕ} (hp : p.Prime) (e : ℕ) (a : ℤ) (ha : ¬(p : ℤ) ∣ a) :
    IsUnit (a : ZMod (p ^ e)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
  apply IsCoprime.pow_left
  rw [← ZMod.isUnit_intCast_iff_isCoprime]
  have : Fact p.Prime := ⟨hp⟩
  exact isUnit_iff_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha)

/-- Convert the integer congruence classification into a statement about
the actual units occurring as orientation coordinates. -/
theorem level_choices {d c a : ℤ} {n : ℕ} (hu : IsUnit (label a : ZMod n))
    (hc : ∀ b, d ∣ generatorPolynomial c b ↔
      label b ≡ label a [ZMOD (n : ℤ)] ∨ label b ≡ -label a [ZMOD (n : ℤ)]) :
    OppositeChoices (n := n) (LevelChoice d c) := by
  refine ⟨hu.unit, fun x => ?_⟩
  constructor
  · rintro ⟨b, hb, he⟩
    rcases (hc b).mp hb with h | h
    · left
      apply Units.ext
      exact he.symm.trans ((ZMod.intCast_eq_intCast_iff _ _ n).mpr h)
    · right
      apply Units.ext
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg] at h
      exact he.symm.trans h
  · rintro (rfl | rfl)
    · exact ⟨a, (hc a).mpr (Or.inl (Int.ModEq.refl _)), rfl⟩
    · refine ⟨1 - a, (hc _).mpr (Or.inr ?_), ?_⟩
      · rw [label_opposite]
      · rw [label_opposite, Int.cast_neg]
        rfl

/-- The subgroup has order 2^(e+1). Its labels live modulo 2^(e+2),
including the subgroup of order two. -/
theorem dyadic_choices (c : ℤ) (hc : 2 ∣ c) (e : ℕ) :
    OppositeChoices (n := 2 ^ (e + 2)) (LevelChoice (2 ^ (e + 1)) c) := by
  obtain ⟨a, _, _, h⟩ := dyadic_orientations c hc e
  have hu : ¬((2 : ℕ) : ℤ) ∣ label a := by unfold label; omega
  apply level_choices (unit_at_power Nat.prime_two (e + 2) _ hu)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- At an odd split prime the subgroup and orientation moduli agree. -/
theorem odd_choices {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : ℕ) (c t : ℤ) (ht : 1 - 4 * c ≡ t ^ 2 [ZMOD (p : ℤ) ^ (e + 1)])
    (hu : ¬(p : ℤ) ∣ t) :
    OppositeChoices (n := p ^ (e + 1)) (LevelChoice ((p : ℤ) ^ (e + 1)) c) := by
  obtain ⟨a, ha, _, h⟩ := odd_orientations hp hp2 e c t ht hu
  have hs : 1 - 4 * c ≡ label a ^ 2 [ZMOD (p : ℤ) ^ (e + 1)] := by
    rw [Int.modEq_iff_dvd, show label a ^ 2 - (1 - 4 * c) = 4 * generatorPolynomial c a by
      unfold label generatorPolynomial; ring]
    exact dvd_mul_of_dvd_right ha _
  have hn : ¬(p : ℤ) ∣ label a := by
    intro hd
    have h' := Int.ModEq.of_dvd (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero e)) (hs.symm.trans ht)
    apply hu
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
    simpa using dvd_add (Int.modEq_iff_dvd.mp h') (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  apply level_choices (unit_at_power hp (e + 1) _ hn)
  simpa only [Nat.cast_pow] using h

end Level

section Inert

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [CharP K ℓ] [Algebra (ZMod ℓ) K]

/-- A Lie coordinate is the ratio of a tangent root and a fixed nonzero
trace-zero element. -/
def LieChoice (δ : ZMod ℓ) (ρ : K) (x : (ZMod ℓ)ˣ) : Prop :=
  ∃ t : K, t ^ 2 = algebraMap (ZMod ℓ) K δ ∧
    algebraMap (ZMod ℓ) K (x : ZMod ℓ) = t / ρ

/-- Inertness forces the tangent into the trace-zero line. Dividing by
ρ therefore produces two opposite prime-field units. -/
theorem inert_choices {δ : ZMod ℓ} (hδ : ¬IsSquare δ)
    {ρ t : K} (hρ : ρ ≠ 0) (hρF : ρ ^ ℓ = -ρ)
    (ht : t ^ 2 = algebraMap (ZMod ℓ) K δ) : OppositeChoices (LieChoice δ ρ) := by
  obtain ⟨hne, hF, _⟩ := inert_differential hδ ht
  obtain ⟨z, hz, _⟩ := inert_coordinate hne hρ hF hρF
  refine ⟨z, fun x => ?_⟩
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases eq_or_eq_neg_of_sq_eq_sq s t (hs.trans ht.symm) with rfl | rfl
    · exact Or.inl (Units.ext ((algebraMap (ZMod ℓ) K).injective (hx.trans hz.symm)))
    · right
      apply Units.ext
      apply (algebraMap (ZMod ℓ) K).injective
      change _ = algebraMap (ZMod ℓ) K (-(z : ZMod ℓ))
      rw [map_neg, hz, hx, neg_div]
  · rintro (rfl | rfl)
    · exact ⟨t, ht, hz⟩
    · refine ⟨-t, by rw [neg_sq, ht], ?_⟩
      change algebraMap (ZMod ℓ) K (-(z : ZMod ℓ)) = _
      rw [map_neg, hz, neg_div]

end Inert

section Scaling

variable {L : ℕ} (h : ∀ i, m i ∣ L)

/-- The integral half-generator rule gives the diagonal multiplier
on all level labels, also at the larger dyadic modulus. -/
theorem diagonal_level {n : ℤ} (hn : IsCoprime n (L : ℤ)) (hodd : Odd n)
    (z : U m) (i : Fin k) (a : ℤ) (ha : (label a : ZMod (m i)) = z i) :
    (label (n * a + (1 - n) / 2) : ZMod (m i)) =
      ((diagonal m h (ZMod.unitOfIsCoprime n hn) * z) i : ZMod (m i)) := by
  rw [label_scale a n hodd, Int.cast_mul, ha, diagonal_mul]

/-- The differential of an integer multiple has the same diagonal action. -/
theorem diagonal_lie {n : ℤ} (hn : IsCoprime n (L : ℤ)) (z : U m) (i : Fin k)
    {K : Type*} [Field K] [Algebra (ZMod (m i)) K] (ρ t : K)
    (ht : algebraMap (ZMod (m i)) K (z i : ZMod (m i)) = t / ρ) :
    algebraMap (ZMod (m i)) K
      ((diagonal m h (ZMod.unitOfIsCoprime n hn) * z) i : ZMod (m i)) =
      (n : K) * t / ρ := by
  rw [diagonal_mul, map_mul, map_intCast, ht, mul_div_assoc]

end Scaling

/-- Each local factor records the actual allowed subset of its units. -/
structure LocalFactor (n : ℕ) where
  large : 2 < n
  allowed : (ZMod n)ˣ → Prop
  choices : OppositeChoices allowed

/-- At level 2^(e+1), use the extra bit in the orientation modulus. -/
def LocalFactor.dyadic (e : ℕ) (c : ℤ) (hc : 2 ∣ c) : LocalFactor (2 ^ (e + 2)) where
  large := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  allowed := LevelChoice (2 ^ (e + 1)) c
  choices := dyadic_choices c hc e

/-- At an odd level prime use its full positive level exponent. -/
def LocalFactor.odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (e : ℕ) (c t : ℤ) (ht : 1 - 4 * c ≡ t ^ 2 [ZMOD (p : ℤ) ^ (e + 1)])
    (hu : ¬(p : ℤ) ∣ t) : LocalFactor (p ^ (e + 1)) where
  large := lt_of_lt_of_le (lt_of_le_of_ne hp.two_le hp2.symm)
    (Nat.le_self_pow (Nat.succ_ne_zero e) p)
  allowed := LevelChoice ((p : ℤ) ^ (e + 1)) c
  choices := odd_choices hp hp2 e c t ht hu

/-- Any seed nonsquare yields a choice of the fixed trace-zero basis
element in the algebraic closure. -/
theorem exists_basis {ℓ : ℕ} [Fact ℓ.Prime] (K : Type*) [Field K] [CharP K ℓ]
    [Algebra (ZMod ℓ) K] [IsAlgClosed K] {δ : ZMod ℓ} (hδ : ¬IsSquare δ) :
    ∃ ρ : K, ρ ≠ 0 ∧ ρ ^ ℓ = -ρ := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (ZMod ℓ) K δ) zero_lt_two
  have h := inert_differential hδ hρ
  exact ⟨ρ, h.1, h.2.1⟩

/-- Work over the algebraic closure at the inert prime. The basis element
ρ may be chosen just once for all varying discriminants. -/
def LocalFactor.lie {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) {K : Type*} [Field K]
    [CharP K ℓ] [Algebra (ZMod ℓ) K] [IsAlgClosed K] {δ : ZMod ℓ}
    (hδ : ¬IsSquare δ) {ρ : K} (hρ : ρ ≠ 0) (hρF : ρ ^ ℓ = -ρ) : LocalFactor ℓ where
  large := hℓ
  allowed := LieChoice δ ρ
  choices := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (ZMod ℓ) K δ) zero_lt_two
    exact inert_choices hδ hρ hρF ht

/-- The full product of the allowed subsets, before choosing bit labels. -/
abbrev Allowed (F : ∀ i, LocalFactor (m i)) :=
  {x : U m // ∀ i, (F i).allowed (x i)}

/-- The labeling is a bijection onto the set of tuples of genuine local
choices, with the exact orbit identity used at the seed. -/
theorem index (F : ∀ i, LocalFactor (m i)) :
    ∃ e : Labels k ≃ Allowed m F, ∀ β₀ β : Labels k,
      (e β).val = (e β₀).val * ∏ i, if β i = β₀ i then 1 else flip m i := by
  have hm (i) := (F i).large
  obtain ⟨z, hz⟩ := realize m hm (fun i => (F i).allowed) (fun i => (F i).choices)
  let f : Labels k → Allowed m F := fun β =>
    ⟨coord m z β, (hz _).mpr ⟨β, rfl, fun _ h => coord_injective m hm z h⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro β γ he
      exact coord_injective m hm z (congrArg Subtype.val he)
    · intro x
      obtain ⟨β, hβ, _⟩ := (hz _).mp x.property
      exact ⟨β, Subtype.ext hβ⟩
  exact ⟨Equiv.ofBijective f hf, seed_orbit m z⟩

theorem card_allowed (F : ∀ i, LocalFactor (m i)) : Nat.card (Allowed m F) = 2 ^ k := by
  obtain ⟨e, _⟩ := index m F
  rw [← Nat.card_congr e]
  simp [Labels]

#print axioms diagonal_nat
#print axioms diagonal_int
#print axioms diagonal_coord
#print axioms dyadic_choices
#print axioms odd_choices
#print axioms realize
#print axioms seed_orbit_of_opposite
#print axioms inert_choices
#print axioms diagonal_level
#print axioms diagonal_lie
#print axioms LocalFactor.dyadic
#print axioms LocalFactor.odd
#print axioms LocalFactor.lie
#print axioms exists_basis
#print axioms index
#print axioms card_allowed
#print axioms finite
#print axioms flip_ne_one
#print axioms independent
#print axioms involutions
#print axioms coord_injective
#print axioms mem_range
#print axioms seed_orbit

end PrimeTwists.OrientationCube
