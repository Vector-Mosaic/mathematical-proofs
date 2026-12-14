import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Algebraicity from a bound at all valuations inverting two

The integral closure of the rationals in the complex numbers is the
intersection of the valuation rings containing it. Each such ring contains
both 2 and its inverse, so the given bound applies to its valuation.
-/

namespace PrimeTwists.Elliptic.Specialize

theorem algebraic_j (j : ℂ)
    (h : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ),
      v 2 = 1 → v j ≤ 1) : IsAlgebraic ℚ j := by
  suffices hj : IsIntegral ℚ j from hj.isAlgebraic
  change j ∈ (integralClosure ℚ ℂ).toSubring
  by_contra hj
  obtain ⟨V, hV, hmiss⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hj
  have hrat (x : ℚ) : V.valuation (algebraMap ℚ ℂ x) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (hV ((integralClosure ℚ ℂ).algebraMap_mem x))
  apply hmiss
  apply (V.valuation_le_one_iff j).mp
  apply h _ V.valuation
  apply le_antisymm
  · simpa only [map_ofNat] using hrat 2
  · apply (V.valuation.one_le_val_iff two_ne_zero).mpr
    simpa only [map_inv₀, map_ofNat] using hrat 2⁻¹

#print axioms algebraic_j
end PrimeTwists.Elliptic.Specialize
