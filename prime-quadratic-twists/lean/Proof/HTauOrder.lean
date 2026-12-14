import HAnalytic
import TCTorsion

/-!
# The exact level of the standard cyclic marking
-/

noncomputable section
namespace PrimeTwists.Hecke
open Complex UpperHalfPlane
open scoped Classical UpperHalfPlane WeierstrassCurve

theorem atTau_order {n : ℕ} (τ : ℍ) (hn : n ≠ 0) :
    addOrderOf (τ.periodPair.weierstrassPoint (1 / (n : ℂ))) = n := by
  let : NeZero n := ⟨hn⟩
  simpa using τ.periodPair.addOrderOf_weierstrassPoint_latticeBasis_div n 1

#print axioms atTau_order
end PrimeTwists.Hecke
