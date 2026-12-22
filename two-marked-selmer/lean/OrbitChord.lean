import OrbitEncoding

/-! On the first double cover the first translation matrix acts by
the Weierstrass chord law, including both exceptional points. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit.Cover

variable {K : Type} [Field K] {a b r s x y u v : K}

theorem translated_x (hx : x ≠ u) (h : curve a b r s x y)
    (h' : curve a b r s u v) (ht : 2*v+a*u+b=0)
    (m : K) (hm : (x-u)*m = y-v) :
    (x-u)*((weier a b r s).toAffine.addX x u m - u) = derivAt a r s u v := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  unfold curve at h h'
  dsimp [addX,weier,WeierstrassCurve.toAffine,derivAt]
  linear_combination h - h' - (y-v)*ht + ((x-u)*m+(y-v)+a*(x-u))*hm

theorem translated_value (ht : 2*v+a*u+b=0)
    (m : K) (hm : (x-u)*m = y-v) (c : K)
    (hc : (x-u)*((weier a b r s).toAffine.addX x u m - u) = c) :
    let W := (weier a b r s).toAffine
    (-c*(2*y+a*x+b) = (x-u)^2*(2*W.addY x u y m+a*W.addX x u m+b)) := by
  dsimp only [addY,negY,negAddY]
  generalize (weier a b r s).toAffine.addX x u m = Z at hc ⊢
  dsimp [weier,WeierstrassCurve.toAffine]
  linear_combination (2*y+a*x+b)*hc + 2*(x-u)*(Z-x)*hm - (x-u)*(Z-x)*ht

theorem translated_coord (hx : x ≠ u)
    (h : (weier a b r s).toAffine.Nonsingular x y)
    (h' : (weier a b r s).toAffine.Nonsingular u v) (ht : 2*v+a*u+b=0) :
    equiv (pull (xMatrix u (derivAt a r s u v)) (encode (Point.some x y h)))
      (encode (Point.some x y h + Point.some u v h')) := by
  let W := (weier a b r s).toAffine
  let m := W.slope x u y v
  have hm : (x-u)*m = y-v := by
    unfold m
    rw [slope_of_X_ne hx]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hx)
  have hc := translated_x hx ((equation_iff_curve ..).mp h.1) ((equation_iff_curve ..).mp h'.1)
    ht m hm
  rw [Point.add_of_X_ne hx]
  refine ⟨x-u,sub_ne_zero.mpr hx,raw_ext ?_ ?_⟩
  · funext i
    fin_cases i
    · simp [scale,pull,encode,xMatrix,sub_eq_add_neg,add_comm]
    · change ( (![1,x] ᵥ* xMatrix u (derivAt a r s u v)) 1) = (x-u)*W.addX x u m
      simp [vecMul,dotProduct,Fin.sum_univ_two,xMatrix]
      unfold W
      simp [addX] at hc
      linear_combination -hc
  change (xMatrix u (derivAt a r s u v)).det * (2*y+a*x+b) =
    (x-u)^2 * (2*W.addY x u y m+a*W.addX x u m+b)
  rw [det_xMatrix]
  exact translated_value ht m hm _ hc

end TwoMarked.Orbit.Cover
