import LocalLiftRealRoots

/-! The exact image of doubling on real Weierstrass points. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift.RealPlace
open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {W : WeierstrassCurve ℝ} {R x y : ℝ}

/-- The duplication quartic has a root strictly above the final cubic root.
The endpoint R+√(t(R)/2) works even when the point is the last two-torsion point. -/
lemma TopRoot.quartic (h : TopRoot W R) (hx : R ≤ x) :
    ∃ u : ℝ, R < u ∧ t W u ^ 2 = g W u * (8*u+4*x+W.b₂) := by
  let F (u : ℝ) := t W u ^ 2 - g W u * (8*u+4*x+W.b₂)
  have hF (u : ℝ) : F u = 4*((u-R)^2-t W R/2)^2 - 4*(x-R)*g W u := by
    have hz := h.root
    dsimp [F,t,T,g,G] at *
    linear_combination -(8*u+4*R+W.b₂)*hz
  have hR : 0 < F R := by
    dsimp [F]; rw [h.root,zero_mul,sub_zero]
    exact sq_pos_of_pos h.pos
  let z := Real.sqrt (t W R/2)
  have hz : 0 < z := Real.sqrt_pos.2 (half_pos h.pos)
  have hB : F (R+z) ≤ 0 := by
    rw [hF,add_sub_cancel_left,show z^2=t W R/2 from Real.sq_sqrt (half_pos h.pos).le]
    have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sub_nonneg.mpr hx))
      (h.above (R+z) (by linarith)).le
    linarith
  have hc : Continuous F := by dsimp [F,t,T,g,G]; fun_prop
  obtain ⟨u,hu,hzero⟩ := intermediate_value_Icc' (show R ≤ R+z by linarith) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F (R+z)) (F R) from ⟨hB,hR.le⟩)
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,sub_eq_zero.mp hzero⟩
  rintro rfl
  exact hR.ne' hzero

lemma TopRoot.half (h : TopRoot W R) (hx : R ≤ x) (P : W.toAffine.Nonsingular x y) :
    IsDouble (Point.some x y P) := by
  obtain ⟨u,hu,hq⟩ := h.quartic hx
  have hu' := h.above u hu
  rcases hx.eq_or_lt with rfl | hx'
  · let v := Real.sqrt (g W u)
    have hv : v ≠ 0 := (Real.sqrt_pos.mpr hu').ne'
    have hv' : v^2 = g W u := Real.sq_sqrt hu'.le
    let m := t W u / v
    have hm : m*v = t W u := div_mul_cancel₀ _ hv
    refine tangent_half W P hv hv' hm ?_ ?_
    · apply mul_right_cancel₀ (pow_ne_zero 2 hv)
      rw [← mul_pow,hm,hq,hv',mul_comm]
    · have hY := (complete W R y).mp P.1
      rw [show G W.b₂ W.b₄ W.b₆ R = 0 from h.root] at hY
      rw [sq_eq_zero_iff.mp hY]
      apply sq_eq_zero_iff.mp
      apply mul_right_cancel₀ (pow_ne_zero 2 hv)
      rw [← mul_pow,show (m*(u-R)-v)*v = (u-R)*t W u - g W u by
        linear_combination (u-R)*hm-hv',zero_mul]
      have hr := h.root
      dsimp [g,t,T,G] at hq hr ⊢
      linear_combination (u-R)^2*hq + (4*u^3+W.b₂*u^2+2*W.b₄*u+W.b₆)*hr
  · exact affine_half W P (h.above _ hx').ne' hu'.ne' hq

/-- The two half-lines in the x-coordinate distinguish the doubling classes.
Infinity belongs to the outer class. -/
def Outer (W : WeierstrassCurve ℝ) (R : ℝ) : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => R ≤ x

lemma TopRoot.chord (h : TopRoot W R) {z w : ℝ}
    (P : W.toAffine.Nonsingular x y) (Q : W.toAffine.Nonsingular z w)
    (hpos : 0 < (R-x)*(R-z)) : Outer W R (Point.some x y P + Point.some z w Q) := by
  by_cases hxy : x=z ∧ y=W.toAffine.negY z w
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]; trivial
  rw [Point.add_some hxy]
  let l := W.toAffine.slope x z y w
  let r := W.toAffine.addX x z l
  change R ≤ r
  have hchord := congrArg (Polynomial.eval R) (addPolynomial_slope P.1 Q.1 hxy)
  rw [addPolynomial_eq] at hchord
  simp only [Cubic.toPoly,eval_neg,eval_mul,eval_add,eval_pow,eval_sub,eval_X,eval_C] at hchord
  have hR := h.root
  have hident : (2*(l*(R-x)+y)+W.a₁*R+W.a₃)^2 = -4*((R-x)*(R-z))*(R-r) := by
    unfold g G b₂ b₄ b₆ at hR
    unfold r l
    linear_combination 4*hchord + hR
  by_contra! hlt
  exact (sq_nonneg _).not_gt (hident.trans_lt
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hpos) (sub_pos.mpr hlt)))

lemma TopRoot.double_outer (h : TopRoot W R) (Q : W.toAffine.Point) : Outer W R (Q+Q) := by
  cases Q with
  | zero => rw [show (Point.zero : W.toAffine.Point) = 0 from rfl,zero_add];trivial
  | some x y P =>
    by_cases hR : R = x
    · subst x
      have hY := (complete W R y).mp P.1
      rw [show G W.b₂ W.b₄ W.b₆ R = 0 from h.root] at hY
      have hy : y = W.toAffine.negY R y := by
        unfold negY; linear_combination sq_eq_zero_iff.mp hY
      rw [Point.add_of_Y_eq rfl hy];trivial
    exact h.chord P P (by rw [←sq]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hR))

theorem TopRoot.double_iff (h : TopRoot W R) (P : W.toAffine.Point) :
    IsDouble P ↔ Outer W R P := by
  constructor
  · rintro ⟨Q,rfl⟩;exact h.double_outer Q
  cases P with
  | zero => exact fun _ => ⟨0,zero_add _⟩
  | some x y P => exact fun hx => h.half hx P

theorem TopRoot.same_lower (h : TopRoot W R) {P Q : W.toAffine.Point}
    (hP : ¬Outer W R P) (hQ : ¬Outer W R Q) : IsDouble (-P+Q) := by
  rw [h.double_iff]
  cases P with
  | zero => exact (hP trivial).elim
  | some x y P =>
    cases Q with
    | zero => exact (hQ trivial).elim
    | some z w Q =>
      rw [Point.neg_some]
      exact h.chord _ _ (mul_pos (sub_pos.mpr (lt_of_not_ge hP)) (sub_pos.mpr (lt_of_not_ge hQ)))

end TwoMarked.LocalLift.RealPlace
