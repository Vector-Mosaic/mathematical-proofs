import SingularFlags
import NodalLift

/-! # Local multiplicity from a smooth point of the discriminant hypersurface -/

noncomputable section
namespace TwoMarked.SingularFlags
open Orbit Glue QuarticGap NodalLift

variable {p : ℕ} [Fact p.Prime]

theorem nodal_ncard (B : Mat ℤ_[p])
    (hs : Smooth (PadicInt.toZMod.mapMatrix B))
    (hn : disc (quarticOf (asPadic B) 0) ≠ 0) :
    (choices (asPadic B)).ncard = (disc (quarticOf (asPadic B) 0)).valuation.toNat / 2 + 1 := by
  obtain ⟨g,hg,hc,hp,hh,ht⟩ := exists_flag hs
  exact NodalLift.nodal_ncard B g hg hc hp hh ht hn

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.nodal_ncard
