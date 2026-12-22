import IncidenceGramCountReduction

/-! # Polynomial size of the integral conic data -/

noncomputable section
namespace TwoMarked.Incidence.Gram.Frame

structure Bounded (A : Frame) (W : ℤ) : Prop where
  one : 1 ≤ W
  u : ∀ i, |A.u i| ≤ W
  C : ∀ i, |A.C (e i)| ≤ W
  D : ∀ i j, |A.D (e i) (e j)| ≤ W
  E : ∀ i, |A.E (e i)| ≤ W
  Eu : |A.E A.u| ≤ W
  k : |A.k| ≤ W
  f : |A.f| ≤ W

namespace Chart
variable {A : Frame} {W : ℤ} (s : A.Chart)

theorem dir_bound (h : A.Bounded W) (i : Fin 4) (L : Row →ₗ[ℤ] ℤ)
    (B : ℤ) (hB : ∀ j, |L (e j)| ≤ B) : |L (s.dir i)| ≤ 2*W*B := by
  have h₀ := zero_le_one.trans h.one
  rw [dir,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,c]
  calc
    _ ≤ W*B + W*B := add_le_add
      (mul_le_mul (h.C _) (hB _) (abs_nonneg _) h₀)
      (mul_le_mul (h.C _) (hB _) (abs_nonneg _) h₀)
    _ = _ := by ring

theorem form_bound (h : A.Bounded W) (i j : Fin 4) :
    |A.D (s.dir i) (s.dir j)| ≤ 6*W^5 := by
  apply (s.dir_bound h j (A.D (s.dir i)) (2*W*W) ?_).trans
  · rw [show 2*W*(2*W*W) = 4*W^3 by ring]
    exact mul_le_mul (by decide) (pow_le_pow_right₀ h.one (by decide))
      (pow_nonneg (zero_le_one.trans h.one) _) (by decide)
  intro k
  rw [A.symm]
  exact s.dir_bound h i (A.D (e k)) W (h.D _)

theorem linear_bound (h : A.Bounded W) (i : Fin 4) : |s.lin (s.dir i)| ≤ 6*W^5 := by
  have h₀ := zero_le_one.trans h.one
  have he := s.dir_bound h i A.E W h.E
  have hd := s.dir_bound h i (A.D (e s.p)) W (h.D _)
  have hk := h.k
  have hc : |s.c| ≤ W := h.C _
  have hu : |s.d| ≤ W := h.u _
  rw [lin,T,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
  calc
    _ ≤ 2*(W*W*(2*W*W)) + W*W*(2*W*W) := by gcongr
    _ = 6*W^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by decide)

theorem const_bound (h : A.Bounded W) {θ : ℤ} (hθ : |θ| ≤ W) : |s.const θ| ≤ 6*W^5 := by
  have h₀ := zero_le_one.trans h.one
  have he := h.E s.p
  have hd := h.D s.p s.p
  have hu : |s.d| ≤ W := h.u _
  have hc : |s.c| ≤ W := h.C _
  have hk := h.k
  have hf := h.f
  have he' := h.Eu
  simp only [const,T,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  simp only [abs_mul,abs_pow]
  calc
    _ ≤ W*W*(W*W*W) + W*W*(W*W*W) + (W*W)^2*W + W^2*W*W*W := by gcongr
    _ = 4*W^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by decide) (by positivity)

theorem slot_bound (h : A.Bounded W) (i : Fin 4) {θ x : ℤ}
    (hθ : |θ| ≤ W) (hx : |x| ≤ W) : |s.slot i θ x| ≤ 6*W^5 := by
  have h₀ := zero_le_one.trans h.one
  have hu := h.u i
  have hd : |s.d| ≤ W := h.u _
  unfold slot
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ W*W + W*W := by gcongr
    _ = 2*W^2 := by ring
    _ ≤ _ := mul_le_mul (by decide) (pow_le_pow_right₀ h.one (by decide))
      (by positivity) (by decide)

end Chart
end TwoMarked.Incidence.Gram.Frame

