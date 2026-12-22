import QuarticGapAlgebra

/-! # Discriminant under the normalized binary quartic action -/

noncomputable section
namespace TwoMarked.QuarticGap
variable {K : Type} [Field K] [CharZero K]

theorem ext_eval {A B : Q K} (h : ∀ x y, eval A x y = eval B x y) : A = B := by
  have ha : A.a = B.a := by simpa [eval] using h 1 0
  have he : A.e = B.e := by simpa [eval] using h 0 1
  unfold eval at h
  ext
  · exact ha
  · apply mul_left_cancel₀ (by norm_num : (12:K) ≠ 0)
    linear_combination h 2 1 - h (-2) 1 - 2 * h 1 1 + 2 * h (-1) 1
  · apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    linear_combination h 1 1 + h (-1) 1 - 2 * ha - 2 * he
  · apply mul_left_cancel₀ (by norm_num : (12:K) ≠ 0)
    linear_combination h 1 2 - h 1 (-2) - 2 * h 1 1 + 2 * h 1 (-1)
  · exact he

theorem diagonal_disc {F G : Q K} {t : K} (ht : t ≠ 0)
    (h : ∀ x y, eval F x (t*y) = t^2*eval G x y) : disc F = disc G := by
  let L : Q K := ⟨F.a, F.b*t, F.c*t^2, F.d*t^3, F.e*t^4⟩
  let R : Q K := ⟨t^2*G.a, t^2*G.b, t^2*G.c, t^2*G.d, t^2*G.e⟩
  have hLR : L = R := by
    apply ext_eval
    intro x y
    dsimp only [L,R,eval]
    unfold eval at h
    linear_combination h x y
  have hL : disc L = t^12 * disc F := by simp only [disc,L]; ring
  have hR : disc R = t^12 * disc G := by simp only [disc,R]; ring
  apply mul_left_cancel₀ (pow_ne_zero 12 ht)
  rw [← hL, ← hR, hLR]

theorem Transforms.disc_eq_pivot {m : Orbit.Small K} {f g : Q K} (h : Transforms m f g)
    (hm : m.det ≠ 0) (h₀ : m 0 0 ≠ 0) : disc f = disc g := by
  let u := m 0 1 / m 0 0
  let v := m 1 0 / m 0 0
  let t := m.det / (m 0 0)^2
  have ht : t ≠ 0 := div_ne_zero hm (pow_ne_zero 2 h₀)
  rw [← shear_disc f u, ← flip_disc g, ← shear_disc (flip g) (-v),
    ← flip_disc (shear (flip g) (-v))]
  apply diagonal_disc ht
  intro x y
  rw [flip_eval, shear_eval (flip g), flip_eval, neg_mul, ← sub_eq_add_neg]
  exact pivot_change h h₀ x y

theorem Transforms.disc_eq {m : Orbit.Small K} {f g : Q K} (h : Transforms m f g)
    (hm : m.det ≠ 0) : disc f = disc g := by
  by_cases h₀ : m 0 0 = 0
  · have h₁ : m 0 1 ≠ 0 := by
      intro hh
      simp [Matrix.det_fin_two, h₀, hh] at hm
    rw [← flip_disc f]
    exact h.col.disc_eq_pivot (by rwa [colSwap_det, neg_ne_zero]) h₁
  · exact h.disc_eq_pivot hm h₀

end TwoMarked.QuarticGap
