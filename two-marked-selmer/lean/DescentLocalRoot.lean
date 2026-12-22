import DescentStrictOrbit

/-! The strict local orbit is the orbit of the zero tensor section B₀. -/
namespace TwoMarked.LocalLift
open Orbit
theorem hasRoot_iff {K : Type} [Field K] [CharZero K] {B : Mat K} {a b r s : K}
    (hd : (weier a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0) (hl : label B = (a,b,r,s)) :
    HasRoot B ↔ ∃ g : G K, g • B = B0 a b r s := by
  rw [← Selmer.Descent.first_root,← Orbit.zero_iff_root hl hd hm]
  constructor <;> rintro ⟨g,hg⟩ <;> exact ⟨g⁻¹,inv_smul_eq_iff.mpr hg.symm⟩

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.hasRoot_iff
