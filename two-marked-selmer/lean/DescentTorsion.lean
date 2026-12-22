import OrbitGeometric
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-! Geometric two-torsion of the marked equation. -/
noncomputable section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine
namespace TwoMarked.Orbit

variable {K : Type} [Field K] {a b r s : K}

theorem two_coordinates {T : (weier a b r s).toAffine.Point} (ht : T+T=0) (hne : T ≠ 0) :
    ∃ x y, ∃ h : (weier a b r s).toAffine.Nonsingular x y,
      T = Point.some x y h ∧ 2*y+a*x+b = 0 := by
  rcases T with _ | ⟨x,y,h⟩
  · exact False.elim (hne rfl)
  refine ⟨x,y,h,rfl,?_⟩
  rw [← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq] at ht
  have e := ht.2
  dsimp [negY,weier] at e
  linear_combination e

theorem two_card [CharZero K] [IsAlgClosed K] (hd : (weier a b r s).Δ ≠ 0) :
    Nat.card {T : (weier a b r s).toAffine.Point // T + T = 0} = 4 := by
  let : (weier a b r s).IsElliptic := (isElliptic_iff _).2 hd.isUnit
  have h := (weier a b r s).toAffine.natCard_setOf_zsmul_eq_zero
    (n := (2 : ℤ)) (by norm_num : ((2 : ℤ) : K) ≠ 0)
  simp only [two_zsmul] at h
  exact h

end TwoMarked.Orbit
#print axioms TwoMarked.Orbit.two_card
#print axioms TwoMarked.Orbit.two_coordinates
