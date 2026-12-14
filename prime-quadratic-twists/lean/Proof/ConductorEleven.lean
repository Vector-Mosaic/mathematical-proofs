import PrimeTwists.Main
import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

/-!
# The conductor of the short equation of 11.a2

The integral equation has coprime discriminant and c₄, hence is globally
minimal and semistable. The conductor is the radical of the minimal
discriminant ideal. A rational change of variables preserves it.
-/

namespace PrimeTwists.Eleven

open WeierstrassCurve TauCeti.WorkedExamples UniqueFactorizationMonoid

def E : ShortCurve := ⟨-13392, -1080432, by norm_num⟩

/-- The original short coordinates are 36x − 12 and 216y + 108 in
the integral model's affine coordinates. -/
def change11 : VariableChange ℚ := ⟨Units.mk0 6 (by norm_num), -12, 0, 108⟩

theorem change11_model : change11 • E.model = curve11a2.baseChange ℚ := by
  ext <;> norm_num [change11, E, ShortCurve.model, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange]

theorem conductorIdeal11 : E.model.algorithmicConductor ℤ = Ideal.span {(11 : ℤ)} := by
  have hc : IsCoprime curve11a2.Δ curve11a2.c₄ := by
    rw [Δ_curve11a2, c₄_curve11a2, Int.isCoprime_iff_gcd_eq_one]
    norm_num
  have hmin : IsGlobalMinimal ℤ (curve11a2.baseChange ℚ) :=
    isGlobalMinimal_baseChange_of_isCoprime curve11a2 hc
  have hs : IsSemistable ℤ (curve11a2.baseChange ℚ) :=
    isSemistable_baseChange_of_isCoprime curve11a2 hc
  have hΔ : algebraMap ℤ ℚ curve11a2.Δ = (curve11a2.baseChange ℚ).Δ := by
    rw [WeierstrassCurve.baseChange, map_Δ]
  have hp : Prime (Ideal.span {(11 : ℤ)}) :=
    Ideal.prime_span_singleton_iff.mpr (by norm_num)
  rw [← algorithmicConductor_smul ℤ change11 E.model]
  rw! [change11_model]
  rw [(isSemistable_iff_algorithmicConductor_eq_radical _).mp hs,
    minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal hmin hΔ, Δ_curve11a2,
    Ideal.span_singleton_neg, ← Ideal.span_singleton_pow, radical_pow_of_prime hp (by decide)]
  simp

theorem conductor11 : conductor E = 11 := by
  rw [conductor, conductorIdeal11, Ideal.absNorm_span_singleton]
  norm_num

#print axioms change11_model
#print axioms conductor11

end PrimeTwists.Eleven
