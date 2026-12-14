import ProjectionBase

/-!
# Positive algebraic rank on the varying twist

A rational point of infinite order rules out rank zero directly over ℤ.
This argument allows torsion elsewhere in the group and needs no finite
generation theorem. Descent preserves the order of the projected point.
-/

namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve

/-- An infinite-order rational point witnesses positive cardinal rank. -/
theorem rank_of_nontorsion (E : ShortCurve) (P : E.model.toAffine.Point)
    (hp : addOrderOf P = 0) : 0 < E.rank := by
  rw [ShortCurve.rank, pos_iff_ne_zero]
  intro h
  obtain ⟨a, ha, hP⟩ := rank_eq_zero_iff.mp h P
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hP
  rw [hp, Nat.cast_zero, zero_dvd_iff] at hd
  exact ha hd

/-- The varying sign eigenpoint descends to a rational point on the
specified twist, with the same infinite order. -/
theorem rank_of_part {B : ShortCurve} {D d : ℤ} (Y : ClassPoint B D d)
    (hd : (d : ℚ) ≠ 0)
    (he : ∀ g : GQ, Tate.act B.model g (part Y) = (Y.qd.χ g : ℤ) • part Y)
    (hi : addOrderOf (part Y) = 0) : 0 < (B.twist d hd).rank := by
  obtain ⟨P, _, hp⟩ := Tate.twist_descent B hd Y.qd (part Y) he
  exact rank_of_nontorsion _ P (hp.trans hi)

#print axioms rank_of_nontorsion
#print axioms rank_of_part

end PrimeTwists.Varying
