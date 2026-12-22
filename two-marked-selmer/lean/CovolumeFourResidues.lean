import CovolumeReduce

/-! # The 48 special linear residues modulo four -/
noncomputable section
open Matrix
open scoped MatrixGroups
namespace TwoMarked.Covolume

abbrev Entries (R : Type) [CommRing R] :=
  {x : R × R × R × R // x.1*x.2.1 - x.2.2.1*x.2.2.2 = 1}

def entries (R : Type) [CommRing R] : SL(2,R) ≃ Entries R where
  toFun g := ⟨(g.val 0 0,g.val 1 1,g.val 0 1,g.val 1 0),
    (Matrix.det_fin_two _).symm.trans g.property⟩
  invFun x := ⟨!![x.val.1,x.val.2.2.1; x.val.2.2.2,x.val.2.1],by
    rw [Matrix.det_fin_two]; exact x.property⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

theorem count_mod_four : Nat.card SL(2,ZMod 4) = 48 := by
  rw [Nat.card_congr (entries _), Nat.card_eq_fintype_card]
  decide

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.count_mod_four
