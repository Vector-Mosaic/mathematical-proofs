import ComponentModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Bound
import TauCeti.NumberTheory.LocalField.Henselian

/-! # Comparing the local minimal discriminant with the given integral equation

The valuation comparison uses the integral discriminant before normalization.
The bound on the smooth index for a minimal model comes from the split and
nonsplit cases of the local component theorem.
-/

open WeierstrassCurve ValuativeRel
open scoped Classical

noncomputable section

namespace TwoMarked.Component

variable {p : ℕ} [Fact p.Prime]

open IsDiscreteValuationRing

local notation "K" => ℚ_[p]
local notation "v" => valuation K
local notation "O" => Valuation.valuationSubring (valuation ℚ_[p])

/-- For nonzero rational integers, the ring valuation equals the rational prime exponent. -/
theorem addVal_int (a : ℤ) (ha : a ≠ 0) :
    addVal O (a : O) = (padicValNat p a.natAbs : ℕ∞) := by
  have hn : (a.natAbs : K) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  have he : addVal O (a.natAbs : O) = (padicValNat p a.natAbs : ℕ∞) := by
    rw [← Padic.natCastValuation_eq_padicValNat p a.natAbs hn]
    exact TauCeti.IsDiscreteValuationRing.addVal_natCast K a.natAbs hn
  refine (le_antisymm (addVal_le_iff_dvd.mpr ?_) (addVal_le_iff_dvd.mpr ?_)).trans he
  · simpa using (Int.cast_dvd_cast (α := O) a (a.natAbs : ℤ)
      (Int.dvd_natAbs.mpr (dvd_refl a)))
  · simpa using (Int.cast_dvd_cast (α := O) (a.natAbs : ℤ) a
      (Int.dvd_natAbs.mp (dvd_refl (a.natAbs : ℤ))))

/-- Passing to the complete ring preserves divisibility of integers by powers of p. -/
theorem p_pow_dvd_intCast (n : ℕ) (a : ℤ) :
    (p : O) ^ n ∣ (a : O) ↔ (p : ℤ) ^ n ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  have hp : Irreducible (p : O) := TauCeti.Padic.irreducible_natCast_self p
  rw [← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hp, nsmul_one, addVal_int a ha,
      ENat.natCast_le_natCast, Nat.padicValNat_def, ← multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr ha),
      ← Int.natAbs_dvd_natAbs]
  simp

/-- At a good prime no separation is needed. -/
theorem smooth_eq_top (A B : ℤ) (h : ¬p ∣ (short A B).Δ.natAbs) :
    smooth p A B = ⊤ := by
  apply Affine.nonsingularReduction_eq_top_of_Δ_notMem
  intro hm
  have hΔ : (integralModel O (model p A B)).Δ = ((short A B).Δ : O) := by
    apply (IsFractionRing.injective O K)
    rw [integralModel_Δ_eq, model_Δ, map_intCast]
  have hm' := Ideal.pow_le_self (I := IsLocalRing.maximalIdeal O) (by decide : 2 ≠ 0) hm
  have he : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)} :=
    (TauCeti.Padic.irreducible_natCast_self p).maximalIdeal_eq
  rw [he, Ideal.mem_span_singleton, hΔ] at hm'
  apply h
  simpa using Int.natAbs_dvd_natAbs.mpr ((p_pow_dvd_intCast (p := p) 1 _).mp
    (by simpa using hm'))

/-- An integral change of scale gives divisibility on the two integral discriminants. -/
theorem dvd_discriminant {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    (C : VariableChange K) [WeierstrassCurve.IsIntegral O (C • W)]
    {u : O} (hu : algebraMap O K u = C.u) :
    (integralModel O (C • W)).Δ ∣ (integralModel O W).Δ := by
  refine ⟨u ^ 12, ?_⟩
  apply (IsFractionRing.injective O K)
  rw [map_mul, map_pow, integralModel_Δ_eq, integralModel_Δ_eq, variableChange_Δ, hu,
    Units.val_inv_eq_inv_val]
  field_simp

/-- If the passage to a minimal integral model has nonpositive scaling exponent,
the given integral equation is itself minimal. -/
theorem minimal_of_scale_ge_one {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    (C : VariableChange K) [IsMinimal O (C • W)] (hu : 1 ≤ v C.u) : IsMinimal O W := by
  have hC : C⁻¹ • (C • W) = W := inv_smul_smul C W
  apply isMinimal_of_valuation_Δ_eq_of_isMinimal_smul O C⁻¹ hC
  refine (valuation_Δ_le_of_isMinimal_smul O C⁻¹ hC).antisymm ?_
  have hinv : v (C.u⁻¹ : Kˣ) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_le_one_of_one_le₀ hu
  let z : O := ⟨_, ((valuation K).mem_valuationSubring_iff _).mpr hinv⟩
  have hz : IsDedekindDomain.HeightOneSpectrum.valuation K (maximalIdeal O) (C.u⁻¹ : Kˣ) ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one (maximalIdeal O) z
  rw [variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left' (pow_le_one' hz _)


/-- Bound the index on any minimal model by the exponent of the *given* discriminant. -/
theorem minimal_index (A B : ℤ) (hd : (short A B).Δ ≠ 0) (C : VariableChange K)
    [IsMinimal O (C • model p A B)] {u : O} (hu : algebraMap O K u = C.u) :
    let H := Affine.nonsingularReduction v (C • model p A B).toAffine
    0 < H.index ∧ H.index ≤ max 4 (padicValNat p (short A B).Δ.natAbs) := by
  have : (model p A B).IsElliptic := model_elliptic p A B hd
  have : PerfectField (IsLocalRing.ResidueField O) := inferInstanceAs (PerfectField 𝓀[K])
  let E := C • model p A B
  have : E.IsElliptic := by unfold E; infer_instance
  have : IsMinimal O E := by unfold E; infer_instance
  have := Affine.finiteIndex_nonsingularReduction v E
  refine ⟨AddSubgroup.index_pos, ?_⟩
  by_cases hs : HasSplitMultiplicativeReduction O E
  · apply le_max_of_le_right
    change (Affine.nonsingularReduction v E.toAffine).index ≤ _
    rw [Affine.index_nonsingularReduction_eq_localMinimalDiscriminantValuation v E]
    unfold E
    rw [localMinimalDiscriminantValuation_smul O C (model p A B), ← ENat.natCast_le_natCast,
      localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_smul O (model p A B) C rfl,
      ← addVal_int (p := p) _ hd, addVal_le_iff_dvd]
    have hΔ : (integralModel O (model p A B)).Δ = ((short A B).Δ : O) := by
      apply (IsFractionRing.injective O K)
      rw [integralModel_Δ_eq, model_Δ, map_intCast]
    rw [← hΔ]
    exact dvd_discriminant C hu
  · exact le_max_of_le_left (Affine.index_nonsingularReduction_le_four v E hs)

end TwoMarked.Component
