import DescentLocalClasses
import LocalMassCubic
import LocalLiftPadicClass
import WitnessReal
import WitnessMass

/-! # Number of soluble orbits over the real and p-adic fields

The count is given by the order of two-torsion times the local
factor associated with doubling.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift

theorem real_rep {a b r s : ℝ} (hd : (E a b r s).Δ ≠ 0)
    (P : (E a b r s).toAffine.Point) : ∃ B, Represents P B := by
  have : (E a b r s).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  by_cases hp : IsDouble P
  · exact ⟨_,Or.inl ⟨hp,rfl⟩⟩
  obtain ⟨_,_,_,_,he,hy,hx⟩ := RealPlace.generic_real P hp
  exact Obstruction.normalize_rep hp he hy hx

theorem real_count {a b r s : ℝ} (hd : (E a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0) :
    Finite (SolubleClasses a b r s) ∧
      2 * Nat.card (SolubleClasses a b r s) = LocalMass.order (E a b r s) := by
  have : (E a b r s).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  obtain ⟨hf,_,hc⟩ := Witness.real_formula (E a b r s)
  refine ⟨Finite.of_equiv _ (solubleClassesEquiv hd hm (real_rep hd)),?_⟩
  rw [solubleClasses_card hd hm (real_rep hd)]
  exact hc

theorem padic_count {p : ℕ} [Fact p.Prime] {a b r s : ℚ_[p]}
    (hd : (E a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0) :
    Finite (SolubleClasses a b r s) ∧
      Nat.card (SolubleClasses a b r s) =
        LocalMass.order (E a b r s) * (if p = 2 then 2 else 1) := by
  have : (E a b r s).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  obtain ⟨hf,_,hc⟩ := Witness.local_formula p (E a b r s)
  refine ⟨Finite.of_equiv _ (solubleClassesEquiv hd hm padic_rep),?_⟩
  rw [solubleClasses_card hd hm padic_rep]
  exact hc

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.real_count
#print axioms TwoMarked.LocalLift.padic_count
