import ObstructionTangent
import OrbitInclusion

/-!
# Translation on the tangent pencil

If U' = U + R with R a nonzero point of order two, the two tangent
slopes differ by 2m+a where m is the secant slope from U to R. In
particular the ratio in the bottom row of g(U)⁻¹g(U') is x(R).
-/

noncomputable section
open TwoMarked.Orbit (weier curve)
open WeierstrassCurve.Affine
namespace TwoMarked.Obstruction.Transport
variable {K : Type} [Field K]

lemma chord {a b r s u A t v m u' : K}
    (ha : curve a b r s u A) (ht : curve a b r s t v)
    (hd : 2*A+a*u+b ≠ 0) (hv : 2*v+a*t+b = 0)
    (hm : A-v = m*(u-t)) (hx : u' = m^2+a*m-u-t) :
    (2*m+a)*(tangent a b r s u A-m) = u-u' := by
  have he : 2*A+a*u+b = (2*m+a)*(u-t) := by linear_combination 2*hm + hv
  have hne := right_ne_zero_of_mul (he.symm.trans_ne hd)
  have hq : u^2+u*t+t^2-r^2-r*s-s^2 = m*(A+v+a*u+b)+a*v := by
    apply mul_left_cancel₀ hne
    unfold curve at ha ht
    linear_combination -ha + ht + (A+v+a*u+b)*hm
  have hl : tangent a b r s u A * (2*A+a*u+b) = 3*u^2-r^2-r*s-s^2-a*A :=
    div_mul_cancel₀ _ hd
  apply mul_left_cancel₀ hne
  rw [← mul_assoc,mul_comm (u-t),← he]
  subst u'
  linear_combination hl + hq - (m+a)*hm

lemma slopes {a b r s u A t v m w C : K}
    (ha : curve a b r s u A) (hc : curve a b r s w C) (ht : curve a b r s t v)
    (hd : 2*A+a*u+b ≠ 0) (hd' : 2*C+a*w+b ≠ 0) (hv : 2*v+a*t+b = 0)
    (hm : A-v = m*(u-t)) (hx : w = m^2+a*m-u-t) (hy : C = -(m*(w-u)+A)-a*w-b) :
    let T := tangent a b r s u A+a
    let T' := tangent a b r s w C+a
    T-T' ≠ 0 ∧ (T-T')*w + (2*C+a*w+b) = t*(T-T') := by
  have h₀ : 2*A+a*u+b = (2*m+a)*(u-t) := by linear_combination 2*hm+hv
  have h₁ := left_ne_zero_of_mul (h₀.symm.trans_ne hd)
  have he := chord ha ht hd hv hm hx
  have hm' : C-v = (-m-a)*(w-t) := by linear_combination hy-hm-hv
  have hx' : u = (-m-a)^2+a*(-m-a)-w-t := by linear_combination hx
  have he' := chord hc ht hd' hv hm' hx'
  have hT : tangent a b r s u A+a-(tangent a b r s w C+a) = 2*m+a := by
    apply mul_left_cancel₀ h₁
    linear_combination he + he'
  dsimp only
  rw [hT]
  exact ⟨h₁, by linear_combination 2*hm'+hv⟩

lemma detect_slope [DecidableEq K] {a b r s u A t v w C : K}
    {p : (weier a b r s).toAffine.Nonsingular u A}
    {q : (weier a b r s).toAffine.Nonsingular w C}
    {h : (weier a b r s).toAffine.Nonsingular t v}
    (hd : 2*A+a*u+b ≠ 0) (hd' : 2*C+a*w+b ≠ 0) (hv : 2*v+a*t+b = 0)
    (ht : Point.some u A p + Point.some t v h = Point.some w C q) :
    let T := tangent a b r s u A+a
    let T' := tangent a b r s w C+a
    T-T' ≠ 0 ∧ (T-T')*w + (2*C+a*w+b) = t*(T-T') := by
  have hp := (Orbit.equation_iff_curve a b r s u A).mp p.1
  have hh := (Orbit.equation_iff_curve a b r s t v).mp h.1
  have hq := (Orbit.equation_iff_curve a b r s w C).mp q.1
  have hu : u ≠ t := by
    rintro rfl
    unfold curve at hp hh
    have h₁ : (A-v)^2=0 := by linear_combination hp-hh-(A-v)*hv
    have h₂ : A-v=0 := sq_eq_zero_iff.mp h₁
    apply hd
    linear_combination 2*h₂+hv
  rw [Point.add_of_X_ne hu,Point.some.injEq] at ht
  obtain ⟨hx,hy⟩ := ht
  let m := (A-v)/(u-t)
  rw [slope_of_X_ne hu] at hx hy
  apply slopes hp hq hh hd hd' hv (m:=m) (div_mul_cancel₀ _ (sub_ne_zero.mpr hu)).symm
  · dsimp [weier,WeierstrassCurve.toAffine,addX] at hx
    unfold m
    linear_combination -hx
  · rw [← hx,← hy]
    rfl

end TwoMarked.Obstruction.Transport
