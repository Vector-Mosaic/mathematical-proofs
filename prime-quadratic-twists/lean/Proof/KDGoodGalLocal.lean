import KDGoodGalBase
import ECAway

/-!
# Inertia fixes torsion at a good model

The reduction kernel over a not necessarily discrete valuation has no
torsion of order prime to the residue characteristic. The proof uses
the squared division polynomial directly over the valuation ring.
-/

noncomputable section
namespace PrimeTwists.Descent

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Filter
open scoped Classical WeierstrassCurve Topology

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation Tate.K Γ) {W : WeierstrassCurve Tate.K}
  [W.IsIntegral v.valuationSubring] {q : ℕ}

/-- The squared division polynomial has leading coefficient q², a unit. -/
private theorem torsion_integral_x (hq : v q = 1)
    {x y : Tate.K} (h : W.toAffine.Nonsingular x y) (hx : q • Point.some x y h = 0) :
    v x ≤ 1 := by
  have hroot := (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h (q : ℤ)).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by rwa [natCast_zsmul]))
  have hn0 : (q : v.valuationSubring) ≠ 0 := by
    intro hz
    have h0 := congrArg (algebraMap v.valuationSubring Tate.K) hz
    rw [map_natCast, map_zero] at h0
    rw [h0, map_zero] at hq
    exact zero_ne_one hq
  let C := integralModel v.valuationSubring W
  have he : W.ΨSq q = (C.ΨSq q).map (algebraMap v.valuationSubring Tate.K) := by
    rw [← map_ΨSq, ← WeierstrassCurve.baseChange, baseChange_integralModel_eq]
  rw [he, Polynomial.eval_map, ← Polynomial.aeval_def] at hroot
  have hint := isIntegral_leadingCoeff_smul _ _ hroot
  rw [C.leadingCoeff_ΨSq (by rwa [Int.cast_natCast]), Algebra.smul_def, map_pow,
    map_intCast, Int.cast_natCast] at hint
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hle : v (algebraMap v.valuationSubring Tate.K a) ≤ 1 := a.property
  rwa [ha, map_mul, map_pow, hq, one_pow, one_mul] at hle

variable [(integralModel v.valuationSubring W).IsElliptic]

private theorem torsion_reduce_zero (hq : v q = 1) {P : W.toAffine.Point}
    (hP : q • P = 0) (hz : Point.reductionHom v P = 0) : P = 0 := by
  rcases (Point.reductionHom_eq_zero_iff v P).mp hz with h | h
  · exact h
  rcases P with _ | ⟨x,y,hxy⟩
  · rfl
  exact False.elim ((torsion_integral_x v hq hxy hP).not_gt h)

private theorem residue_of_close {x y : Tate.K} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (h : v (x - y) < 1) :
    residue _ (⟨x,hx⟩ : v.valuationSubring) = residue _ (⟨y,hy⟩ : v.valuationSubring) := by
  rw [← sub_eq_zero, ← map_sub]
  by_contra hne
  have h' := (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mp
    ((residue_ne_zero_iff_isUnit _).mp hne)
  exact h.ne h'

private theorem reduction_inertia {g : GQ} (hW : W.map g.toRingHom = W)
    (hg : ∀ x : Tate.K, v x ≤ 1 → v (g x - x) < 1)
    (hq : v q = 1) (P : W.toAffine.Point) (hP : q • P = 0) :
    Point.reductionHom v
      ((AddEquiv.cast (M := fun V : WeierstrassCurve Tate.K ↦ V.toAffine.Point) hW)
        (P.mapAlong g.toRingHom g.toRingHom.injective)) = Point.reductionHom v P := by
  rw [AddEquiv.cast_apply]
  rcases P with _ | ⟨x,y,h⟩
  · rw [← Point.zero_def, Point.mapAlong_zero, Point.cast_zero hW]
  have hx := torsion_integral_x v hq h hP
  have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
  have hx' : v (g x) ≤ 1 := by simpa using v.map_add_le (hg x hx).le hx
  have hns := (some_mem_nonsingularReduction_iff v h hx).mp (by simp)
  rw [Point.mapAlong_some, Point.cast_some hW]
  suffices he : ∀ hgxy : W.toAffine.Nonsingular (g x) (g y),
      Point.reductionHom v (Point.some (g x) (g y) hgxy) =
        Point.reductionHom v (Point.some x y h) from he _
  intro hgxy
  have hns' := (some_mem_nonsingularReduction_iff v hgxy hx').mp (by simp)
  rw [Point.reductionHom_some_of_valuation_le_one v h hx hns,
    Point.reductionHom_some_of_valuation_le_one v hgxy hx' hns', Point.some.injEq]
  exact ⟨residue_of_close v hx' hx (hg x hx), residue_of_close v (valuation_y_le_one_of_valuation_x_le_one v hgxy.left hx') hy (hg y hy)⟩

theorem galTorsion_good [W.IsElliptic] {g : GQ} (hW : W.map g.toRingHom = W)
    (hg : ∀ x : Tate.K, v x ≤ 1 → v (g x - x) < 1)
    [Fact q.Prime] (hq : v q = 1) :
    galTorsion hW q = 1 := by
  apply LinearEquiv.ext
  intro P
  apply Subtype.ext
  change (galTorsion hW q P).val = P.val
  have hp := AddSubgroup.torsionBy.nsmul_iff.mp P.property
  have hp' := AddSubgroup.torsionBy.nsmul_iff.mp (galTorsion hW q P).property
  apply sub_eq_zero.mp
  apply torsion_reduce_zero v hq
  · rw [nsmul_sub,hp,hp',sub_self]
  · rw [map_sub, sub_eq_zero, galTorsion_apply]
    exact reduction_inertia v hW hg hq _ hp

#print axioms galTorsion_good

end PrimeTwists.Descent
