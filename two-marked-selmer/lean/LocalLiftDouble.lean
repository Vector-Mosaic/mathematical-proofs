import LocalLiftHensel

/-! A halving criterion for the actual affine Weierstrass group. -/
noncomputable section
namespace TwoMarked.LocalLift
open WeierstrassCurve WeierstrassCurve.Affine

section Field
variable {K : Type} [Field K] [CharZero K]
variable {c d e x u Y : K}

/-- The ordinate of the half is rational. It is recovered from the given
ordinate Y and the chosen root u of the duplication quartic. -/
lemma tangent (hy : Y ^ 2 = G c d e x) (hy0 : Y ≠ 0)
    (hu0 : G c d e u ≠ 0) (hu : T c d u ^ 2 = G c d e u * (8*u+4*x+c)) :
    ∃ v m : K, v ≠ 0 ∧ v^2 = G c d e u ∧ m*v = T c d u ∧
      m^2 = 8*u + 4*x + c ∧ m*(u-x)-v = Y := by
  let v := ((u-x)*T c d u - G c d e u) / Y
  have h1 : v*Y = (u-x)*T c d u - G c d e u := div_mul_cancel₀ _ hy0
  have h2 : v^2 = G c d e u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hy0)
    rw [← mul_pow, h1, hy]
    unfold T G at *
    linear_combination (u-x)^2 * hu
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h2
    exact hu0 h2.symm
  let m := T c d u / v
  have hm : m*v = T c d u := div_mul_cancel₀ _ hv
  refine ⟨v,m,hv,h2,hm,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hv)
    rw [← mul_pow, hm, hu, h2, mul_comm]
  · apply mul_left_cancel₀ hv
    linear_combination (u-x)*hm - h2 - h1

lemma complete (W : WeierstrassCurve K) (x y : K) :
    W.toAffine.Equation x y ↔ (2*y+W.a₁*x+W.a₃)^2 = G W.b₂ W.b₄ W.b₆ x := by
  rw [equation_iff]
  unfold G b₂ b₄ b₆
  constructor
  · intro h; linear_combination 4*h
  · intro h; linear_combination h/4

omit [CharZero K] in
lemma mk_equal (W : Affine K) {x y z t : K}
    (h : W.Nonsingular x y) (h' : W.Nonsingular z t) (hx : x=z) (hy : y=t) :
    Point.some x y h = Point.some z t h' := by
  subst z; subst t; rfl

theorem tangent_half [DecidableEq K] (W : WeierstrassCurve K) {y v m : K}
    (P : W.toAffine.Nonsingular x y) (hv : v ≠ 0)
    (hv2 : v^2 = G W.b₂ W.b₄ W.b₆ u) (hmv : m*v = T W.b₂ W.b₄ u)
    (hm2 : m^2 = 8*u + 4*x + W.b₂) (hm : m*(u-x)-v = 2*y+W.a₁*x+W.a₃) :
    ∃ Q : W.toAffine.Point, Q+Q = Point.some x y P := by
  let z := (v-W.a₁*u-W.a₃)/2
  have hz : 2*z+W.a₁*u+W.a₃ = v := by dsimp [z]; ring
  have hzn : z ≠ W.toAffine.negY u z := by
    unfold negY
    exact fun he => hv (by linear_combination he - hz)
  have hQ : W.toAffine.Nonsingular u z := by
    rw [nonsingular_iff, complete, hz]
    exact ⟨hv2, Or.inr hzn⟩
  let l := (m-W.a₁)/2
  have hs : W.toAffine.slope u u z z = l := by
    rw [slope_of_Y_ne rfl hzn, div_eq_iff (sub_ne_zero.mpr hzn)]
    unfold negY
    unfold T b₂ b₄ at hmv
    dsimp [l]
    linear_combination -hmv/2 - m*hz/2
  have hadd : W.toAffine.addX u u l = x := by
    unfold addX
    dsimp [l]
    unfold b₂ at hm2
    linear_combination hm2/4
  have hyy : W.toAffine.addY u u z l = y := by
    unfold addY negAddY
    rw [hadd]
    unfold negY
    dsimp [l]
    linear_combination (hm - hz)/2
  refine ⟨Point.some _ _ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hzn]
  exact mk_equal W.toAffine _ P (by rw [hs,hadd]) (by rw [hs,hyy])

theorem affine_half [DecidableEq K] (W : WeierstrassCurve K) {y : K} (P : W.toAffine.Nonsingular x y)
    (hx : G W.b₂ W.b₄ W.b₆ x ≠ 0) (hu : G W.b₂ W.b₄ W.b₆ u ≠ 0)
    (h : T W.b₂ W.b₄ u ^ 2 = G W.b₂ W.b₄ W.b₆ u * (8*u+4*x+W.b₂)) :
    ∃ Q : W.toAffine.Point, Q+Q = Point.some x y P := by
  classical
  have hy := (complete W x y).mp P.1
  have hy0 : 2*y+W.a₁*x+W.a₃ ≠ 0 := fun hz => hx (by rw [← hy,hz]; norm_num)
  obtain ⟨v,m,hv,hv2,hmv,hm2,hm⟩ := tangent hy hy0 hu h
  exact tangent_half W P hv hv2 hmv hm2 hm
end Field

section Padic
variable {p : ℕ} [Fact p.Prime] {c d e x : ℚ_[p]}

lemma two_bound : ‖(2 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 2
lemma four_bound : ‖(4 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 4

lemma leading_nonzero (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hx : 1 < ‖4*x‖) : G c d e x ≠ 0 := by
  have hx1 : 1 < ‖x‖ := hx.trans_le (by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) four_bound)
  have hx0 := norm_pos_iff.mp (zero_lt_one.trans hx1)
  have hi := (inv_lt_one_of_one_lt₀ hx1).le
  rw [← norm_inv] at hi
  have hbound : ‖c + 2*d*x⁻¹ + e*(x⁻¹)^2‖ ≤ 1 :=
    add_le (add_le hc (mul_le (mul_le two_bound hd) hi)) (mul_le he (pow_le hi _))
  intro h
  have heq : 4*x = -(c + 2*d*x⁻¹ + e*(x⁻¹)^2) := by
    unfold G at h
    field_simp
    linear_combination h
  rw [heq, norm_neg] at hx
  exact hx.not_ge hbound

def IsDouble {K : Type} [Field K] [DecidableEq K] {W : Affine K} (P : W.Point) : Prop :=
  ∃ Q : W.Point, Q+Q = P

variable [DecidableEq ℚ_[p]]

/-- Direct p-adic divisibility on a general Weierstrass equation. -/
theorem near_infinity {W : WeierstrassCurve ℚ_[p]} {y : ℚ_[p]}
    (hc : ‖W.b₂‖ ≤ 1) (hd : ‖W.b₄‖ ≤ 1) (he : ‖W.b₆‖ ≤ 1)
    (P : W.toAffine.Nonsingular x y) (hx : 1 < ‖16*x‖) :
    IsDouble (Point.some x y P) := by
  have hx' : 1 < ‖4*x‖ := hx.trans_le (by
    rw [show 16*x = 4*(4*x) by ring, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) four_bound)
  obtain ⟨u,hu,hu'⟩ := quartic_solution hc hd he hx
  exact affine_half W P (leading_nonzero hc hd he hx') (leading_nonzero hc hd he hu) hu'
end Padic
end TwoMarked.LocalLift
