import ClassBoundNorm

/-!
# Common scale for the norm curves

At R = D^(1/6), the generators from the ideal argument have house
at most 9 R². Their projections have house at most 162 R² and the
short equations and marked points fit the box with parameter H=20R.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]


private lemma shift_le (hK : finrank ℚ K = 3) {z : 𝓞 K} {X : ℝ}
    (h : ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ X) : |(shift z:ℝ)| ≤ 9*X := by
  have hg (i : Fin 3) : ‖root hK z i‖ ≤ X := h (embs hK i).toRingHom
  rw [shift,Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
    ← Complex.norm_intCast, trace_eq hK]
  calc
    _ ≤ 3 * ((X + X) + X) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hg 0) (hg 1))) (hg 2))
    _ = _ := by ring

private lemma norm_le (hK : finrank ℚ K = 3) {z : 𝓞 K} {X : ℝ}
    (h : ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ X) : |(nm z:ℝ)| ≤ X^3 := by
  have hg (i : Fin 3) : ‖root hK z i‖ ≤ X := h (embs hK i).toRingHom
  have hx := (norm_nonneg _).trans (hg 0)
  rw [← Complex.norm_intCast, norm_eq hK, norm_mul, norm_mul, pow_succ, sq]
  exact mul_le_mul (mul_le_mul (hg 0) (hg 1) (norm_nonneg _) hx) (hg 2)
    (norm_nonneg _) (by positivity)

private lemma lin_le (hK : finrank ℚ K = 3) {z : 𝓞 K} {X : ℝ}
    (ht : Algebra.trace ℤ (𝓞 K) z = 0)
    (h : ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ X) : |(lin z:ℝ)| ≤ 3*X^2 := by
  have hg (i : Fin 3) : ‖root hK z i‖ ≤ X := h (embs hK i).toRingHom
  have hh (i j : Fin 3) : ‖root hK z i * root hK z j‖ ≤ X^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul (hg i) (hg j) (norm_nonneg _) ((norm_nonneg _).trans (hg 0))
  rw [← Complex.norm_intCast,lin_eq hK ht]
  calc
    _ ≤ X^2 + X^2 + X^2 := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hh 0 1) (hh 0 2))) (hh 1 2))
    _ = _ := by ring

lemma projection_le (hK : finrank ℚ K = 3) {z : 𝓞 K} {R : ℝ}
    (h : ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ 9*R^2) :
    ∀ φ : K →+* ℂ, ‖φ (proj z:K)‖ ≤ 162*R^2 := by
  intro φ
  have hz : (proj z:K) = 9 * (z:K) - shift z := by
    change algebraMap (𝓞 K) K ((9:𝓞 K) * z - shift z) = _
    rw [map_sub,map_mul,map_ofNat,map_intCast]
  rw [hz,map_sub,map_mul,map_ofNat,map_intCast]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_intCast, Complex.norm_ofNat]
  linarith [h φ,shift_le hK h]

lemma model_le (hK : finrank ℚ K = 3) {w : 𝓞 K} {R : ℝ}
    (ht : Algebra.trace ℤ (𝓞 K) w = 0)
    (h : ∀ φ : K →+* ℂ, ‖φ (w:K)‖ ≤ 162*R^2) :
    |(lin w:ℝ)| ≤ (20*R)^4 ∧ |(nm w:ℝ)| ≤ (20*R)^6 := by
  constructor
  · exact (lin_le hK ht h).trans (by nlinarith [sq_nonneg (R^2)])
  · exact (norm_le hK h).trans (by nlinarith [sq_nonneg (R^3)])

lemma point_le (hK : finrank ℚ K = 3) {z : 𝓞 K} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ 9*R^2) (n : ℤ)
    (hn : Algebra.norm ℤ z = n^2) :
    |(shift z:ℝ)| ≤ (20*R)^2 ∧ |((27*n:ℤ):ℝ)| ≤ (20*R)^3 := by
  constructor
  · exact (shift_le hK h).trans (by nlinarith [sq_nonneg R])
  · have hh := norm_le hK h
    rw [nm,hn,Int.cast_pow,abs_of_nonneg (sq_nonneg _)] at hh
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [sq_abs,Int.cast_mul,Int.cast_ofNat]
    nlinarith [pow_nonneg hR 6]

end TwoMarked.ClassBound
