module

public import PrimeTwists.Tate
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Good reduction away from a fixed set of primes

For a finite set of rational numbers one integer excludes every prime
dividing a nonzero numerator or a denominator. Apply this to the five
Weierstrass coefficients and the discriminant. The resulting good model
has special fibre defined over the prime field, independently of the
valuation of the algebraic closure above the prime.
-/

namespace PrimeTwists.Tate
open scoped WeierstrassCurve
open WeierstrassCurve

section Units

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {p : ℕ} (v : Valuation K Γ₀) (hp : v (p : K) < 1)

include hp in
theorem nat_unit_of_coprime {n : ℕ} (hn : Nat.Coprime p n) : v (n : K) = 1 := by
  have hO := Valuation.valuationSubring.integers v
  obtain ⟨a, b, hab⟩ := hn.cast (R := ↥v.valuationSubring)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with hu | hu
  · have h := hO.isUnit_iff_valuation_eq_one.mp (isUnit_of_mul_isUnit_right hu)
    rw [map_natCast] at h
    exact (hp.ne h).elim
  · have h := hO.isUnit_iff_valuation_eq_one.mp (isUnit_of_mul_isUnit_right hu)
    rwa [map_natCast] at h

include hp in
theorem int_unit_of_coprime {d : ℤ} (hd : Nat.Coprime p d.natAbs) : v (d : K) = 1 := by
  have h := nat_unit_of_coprime v hp hd
  rcases Int.natAbs_eq d with e | e
  · rw [e, Int.cast_natCast]
    exact h
  · rw [e, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
    exact h

include hp in
theorem rat_unit_of_coprime {q : ℚ} (hn : Nat.Coprime p q.num.natAbs)
    (hd : Nat.Coprime p q.den) : v (q : K) = 1 := by
  rw [Rat.cast_def, map_div₀, int_unit_of_coprime v hp hn,
    nat_unit_of_coprime v hp hd, div_one]

end Units

/-- One exceptional modulus works for every valuation above a good prime
and every nonzero member of the given finite set. -/
theorem rational_units_away (S : Finset ℚ) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], Nat.Coprime p M →
      ∀ {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀),
        v (p : K) < 1 → ∀ q ∈ S, q ≠ 0 → v (q : K) = 1 := by
  refine ⟨∏ q ∈ S.erase 0, q.num.natAbs * q.den, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr
      (Finset.mem_erase.mp hq).1)) q.den_ne_zero
  · intro p _ hc Γ₀ _ v hp q hq hne
    obtain ⟨hn, hd⟩ := Nat.coprime_mul_iff_right.mp
      (Nat.coprime_prod_right_iff.mp hc q (Finset.mem_erase.mpr ⟨hne, hq⟩))
    exact rat_unit_of_coprime v hp hn hd

section Reduction

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {p : ℕ} [Fact p.Prime]

private theorem rat_algebraMap (q : ℚ) : algebraMap ℚ K q = (q : K) := by
  simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q

/-- An integral rational coefficient reduces to the image of its numerator
divided by its denominator in the prime field. Integrality and coprimality
rule out a vanishing denominator. -/
theorem residue_rational [Algebra (ZMod p) (IsLocalRing.ResidueField v.valuationSubring)]
    (x : v.valuationSubring) (q : ℚ) (hx : algebraMap v.valuationSubring K x = (q : K)) :
    IsLocalRing.residue _ x = algebraMap (ZMod p) (IsLocalRing.ResidueField v.valuationSubring)
      ((q.num : ZMod p) / (q.den : ZMod p)) := by
  let k := IsLocalRing.ResidueField v.valuationSubring
  have h : x * (q.den : v.valuationSubring) = (q.num : v.valuationSubring) := by
    apply (Valuation.valuationSubring.integers v).hom_inj
    rw [map_mul, map_natCast, map_intCast, hx, Rat.cast_def,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have he := congrArg (IsLocalRing.residue v.valuationSubring) h
  rw [map_mul, map_natCast, map_intCast] at he
  have hc : IsCoprime (q.num : k) (q.den : k) := by
    simpa only [Int.cast_natCast] using (q.isCoprime_num_den.intCast (R := k))
  have hd : (q.den : k) ≠ 0 := by
    intro hz
    exact (hc.ne_zero_or_ne_zero.resolve_right (not_not.mpr hz))
      (by rw [← he, hz, mul_zero])
  rw [map_div₀, map_intCast, map_natCast, eq_div_iff hd]
  exact he

/-- The reduced equation is fixed once the rational equation and the prime
are fixed. The equality with a special fibre will require integrality. -/
noncomputable def reducedEquation (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    WeierstrassCurve (ZMod p) :=
  let f (q : ℚ) := (q.num : ZMod p) / (q.den : ZMod p)
  ⟨f E.a₁, f E.a₂, f E.a₃, f E.a₄, f E.a₆⟩

theorem residue_integralModel [Algebra (ZMod p) (IsLocalRing.ResidueField v.valuationSubring)]
    (E : WeierstrassCurve ℚ) [WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K)] :
    (integralModel v.valuationSubring (E⁄K)).map (IsLocalRing.residue _) =
      (reducedEquation E p).baseChange (IsLocalRing.ResidueField v.valuationSubring) := by
  apply WeierstrassCurve.ext
  · apply residue_rational v _ E.a₁
    rw [integralModel_a₁_eq, baseChange, map_a₁, rat_algebraMap]
  · apply residue_rational v _ E.a₂
    rw [integralModel_a₂_eq, baseChange, map_a₂, rat_algebraMap]
  · apply residue_rational v _ E.a₃
    rw [integralModel_a₃_eq, baseChange, map_a₃, rat_algebraMap]
  · apply residue_rational v _ E.a₄
    rw [integralModel_a₄_eq, baseChange, map_a₄, rat_algebraMap]
  · apply residue_rational v _ E.a₆
    rw [integralModel_a₆_eq, baseChange, map_a₆, rat_algebraMap]

/-- If the integral model is elliptic then so is the prime-field equation.
The conclusion follows by testing its discriminant in the residue field. -/
theorem reducedEquation_isElliptic
    [Algebra (ZMod p) (IsLocalRing.ResidueField v.valuationSubring)]
    (E : WeierstrassCurve ℚ) [WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K)]
    [(integralModel v.valuationSubring (E⁄K)).IsElliptic] :
    (reducedEquation E p).IsElliptic := by
  have h := (integralModel v.valuationSubring (E⁄K)).isUnit_Δ.map
    (IsLocalRing.residue v.valuationSubring)
  rw [← map_Δ, residue_integralModel (p := p) v E, baseChange, map_Δ] at h
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  exact fun hz => h.ne_zero (by rw [hz, map_zero])

end Reduction

/-- All nonzero coefficients and the discriminant are required to be
units. This suffices for integrality and ellipticity over the valuation ring. -/
private theorem good_of_units (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (h : ∀ q ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆, E.Δ} : Finset ℚ),
      q ≠ 0 → v (q : K) = 1) :
    ∃ hi : WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K),
      letI := hi
      (integralModel v.valuationSubring (E⁄K)).IsElliptic := by
  have lift (q : ℚ) (hq : q ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆, E.Δ} : Finset ℚ)) :
      ∃ x, algebraMap v.valuationSubring K x = algebraMap ℚ K q := by
    have hmem : (q : K) ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff]
      rcases eq_or_ne q 0 with rfl | hn
      · simp
      · exact (h q hq hn).le
    exact ⟨⟨_, hmem⟩, (rat_algebraMap q).symm⟩
  have hi : WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K) :=
    isIntegral_of_exists_lift _ (lift E.a₁ (by simp)) (lift E.a₂ (by simp))
      (lift E.a₃ (by simp)) (lift E.a₄ (by simp)) (lift E.a₆ (by simp))
  refine ⟨hi, ?_⟩
  rw [isElliptic_iff, (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one,
    integralModel_Δ_eq, baseChange, map_Δ, rat_algebraMap]
  exact h E.Δ (by simp) E.isUnit_Δ.ne_zero

/-- A single integer works for every prime away from its factors and
every valuation above that prime. The reduced equation is over the prime field. -/
theorem good_reduction_away (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], Nat.Coprime p M →
      ∀ {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀),
        v (p : K) < 1 →
        let k := IsLocalRing.ResidueField v.valuationSubring
        ∀ [CharP k p] [Algebra (ZMod p) k],
          ∃ hi : WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K),
            letI := hi
            ∃ _hg : (integralModel v.valuationSubring (E⁄K)).IsElliptic,
              ∃ C : WeierstrassCurve (ZMod p), C.IsElliptic ∧
                (integralModel v.valuationSubring (E⁄K)).map (IsLocalRing.residue _) =
                  C.baseChange k := by
  obtain ⟨M, hM, h⟩ := rational_units_away {E.a₁, E.a₂, E.a₃, E.a₄, E.a₆, E.Δ}
  refine ⟨M, hM, ?_⟩
  intro p _ hc Γ₀ _ v hp k _ _
  obtain ⟨hi, hg⟩ := good_of_units E v (h p hc v hp)
  exact ⟨hi, hg, reducedEquation E p, reducedEquation_isElliptic v E,
    residue_integralModel v E⟩

#print axioms good_reduction_away
#print axioms reducedEquation_isElliptic
#print axioms reducedEquation

#print axioms residue_rational
#print axioms residue_integralModel
#print axioms nat_unit_of_coprime
#print axioms int_unit_of_coprime
#print axioms rat_unit_of_coprime
#print axioms rational_units_away

end PrimeTwists.Tate
