import TCUniformization
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Weierstrass coordinates under a finite extension of lattices

Regroup the absolutely convergent differences over the cosets of the
smaller lattice. In particular the quadratic terms are never summed
separately. Both functions take the value zero on the lattice, agreeing
there with the coordinates assigned to the point at infinity.
-/

noncomputable section

namespace PrimeTwists.Elliptic.Specialize

open Complex WeierstrassCurve.Affine

private theorem coord_x (L : PeriodPair) (z : ℂ) :
    (L.weierstrassPoint z).xCoord = L.weierstrassP z := by
  by_cases h : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem h, Point.xCoord_zero]
    exact (L.weierstrassP_coe ⟨z, h⟩).symm
  · rw [L.weierstrassPoint_of_notMem h, Point.xCoord_some]

private theorem coord_y (L : PeriodPair) (z : ℂ) :
    (L.weierstrassPoint z).yCoord = L.derivWeierstrassP z / 2 := by
  by_cases h : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem h, Point.yCoord_zero]
    have hz : L.derivWeierstrassP z = 0 := L.derivWeierstrassP_coe ⟨z, h⟩
    rw [hz, zero_div]
  · rw [L.weierstrassPoint_of_notMem h, Point.yCoord_some]

variable {I : Type} [Fintype I] (L M : PeriodPair) (a : I → ℂ)
    (e : I × L.lattice ≃ M.lattice) (he : ∀ i w, (e (i, w) : ℂ) = (w : ℂ) - a i)

include he in
private theorem regroup (z : ℂ) (f : ℂ → ℂ) (g : PeriodPair → ℂ → ℂ)
    (h0 : g M 0 = 0)
    (hs : ∀ (T : PeriodPair) (x y : ℂ),
      HasSum (fun w : T.lattice ↦ f (x - w) - f (y - w)) (g T x - g T y)) :
    g M z = ∑ i, (g L (z + a i) - g L (a i)) := by
  have h := e.hasSum_iff.mpr (hs M z 0)
  rw [h0, sub_zero] at h
  refine HasSum.unique (h.prod_fiberwise ?_) (hasSum_fintype _)
  intro i
  refine (hs L (z + a i) (a i)).congr_fun ?_
  intro w
  simp only [Function.comp_apply, he]
  rw [show z - ((w : ℂ) - a i) = z + a i - w by ring,
      show (0 : ℂ) - ((w : ℂ) - a i) = a i - w by ring]

include he in
theorem period_sum_all (z : ℂ) :
    (M.weierstrassPoint z).xCoord = ∑ i, ((L.weierstrassPoint (z + a i)).xCoord -
        (L.weierstrassPoint (a i)).xCoord) ∧
    (M.weierstrassPoint z).yCoord = ∑ i, ((L.weierstrassPoint (z + a i)).yCoord -
        (L.weierstrassPoint (a i)).yCoord) := by
  simp only [coord_x, coord_y]
  constructor
  · refine regroup L M a e he z (fun t ↦ 1 / t ^ 2) PeriodPair.weierstrassP
      M.weierstrassP_zero ?_
    intro T x y
    refine ((T.hasSum_weierstrassP x).sub (T.hasSum_weierstrassP y)).congr_fun ?_
    intro w
    simp only [sub_sub_sub_cancel_right]
  · refine regroup L M a e he z (fun t ↦ -2 / t ^ 3 / 2)
      (fun T t ↦ T.derivWeierstrassP t / 2) (by simp) ?_
    intro T x y
    exact ((T.hasSum_derivWeierstrassP x).div_const 2).sub
      ((T.hasSum_derivWeierstrassP y).div_const 2)

include he in
theorem period_sum (z : ℂ) (_hz : z ∉ M.lattice) :
    (M.weierstrassPoint z).xCoord = ∑ i, ((L.weierstrassPoint (z + a i)).xCoord -
        (L.weierstrassPoint (a i)).xCoord) ∧
    (M.weierstrassPoint z).yCoord = ∑ i, ((L.weierstrassPoint (z + a i)).yCoord -
        (L.weierstrassPoint (a i)).yCoord) :=
  period_sum_all L M a e he z

#print axioms period_sum

end PrimeTwists.Elliptic.Specialize
