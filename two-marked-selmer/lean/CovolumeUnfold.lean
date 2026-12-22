import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Unfolding an orbit weight

The weight is normalized on each orbit that meets the cutoff.  Using nonnegative
integrals permits a discontinuous cutoff and needs no a priori integrability.
-/
open MeasureTheory
open scoped ENNReal

namespace TwoMarked.Covolume

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X]
  [MeasurableSpace X] [MeasurableConstSMul Γ X] {μ : Measure X}
  [SMulInvariantMeasure Γ X μ] {s : Set X}

theorem unfold_orbits (h : IsFundamentalDomain Γ s μ) (f : X → ℝ≥0∞)
    (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) = ∫⁻ x in s, ∑' γ : Γ, f (γ • x) ∂μ := by
  rw [h.lintegral_eq_tsum'', lintegral_tsum]
  exact fun γ => (hf.comp_quasiMeasurePreserving
    (measurePreserving_smul γ μ).quasiMeasurePreserving).restrict

theorem unfolded_mass (h : IsFundamentalDomain Γ s μ) (f : X → ℝ≥0∞)
    (hf : AEMeasurable f μ) {B : Set X} (hB : MeasurableSet B)
    (hwt : ∀ᵐ x ∂μ.restrict s, ∑' γ : Γ, f (γ • x) = B.indicator (fun _ => 1) x) :
    (∫⁻ x, f x ∂μ) = μ (B ∩ s) := by
  rw [unfold_orbits h f hf, lintegral_congr_ae hwt, lintegral_indicator hB, setLIntegral_one,
    Measure.restrict_apply hB]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.unfolded_mass
