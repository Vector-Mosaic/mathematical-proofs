import SingularFlags

/-! # Geometric uniqueness of the singular flag

The statements apply over any field. Every stationary vector in a slot
is a multiple of the first row of the coordinate change. In the centered
chart the residual quadratic is separable and misses that row. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [Field K]

theorem stationary_centered {B : Mat K} (hc : Centered B) (hs : Smooth B)
    {i : Fin 4} {x y : K} (h : Stationary (quarticOf B i) x y) : y = 0 := by
  obtain ⟨ha,hb⟩ := aligned_of_centered hc i
  obtain ⟨_,hn,_⟩ := regular_factors hc hs i
  let f := quarticOf B i
  by_contra hy
  have h₁ : (2*f.c*x + f.d*y)*y^2 = 0 := by
    have ht : dx f x y = 0 := h.1
    unfold dx at ht
    rw [show f.a = 0 from ha, show f.b = 0 from hb] at ht
    linear_combination ht
  have h₂ : (2*f.c*x^2 + 3*f.d*x*y + 4*f.e*y^2)*y = 0 := by
    have ht : dy f x y = 0 := h.2
    unfold dy at ht
    rw [show f.b = 0 from hb] at ht
    linear_combination ht
  have hu := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero 2 hy)
  have hv := (mul_eq_zero.mp h₂).resolve_right hy
  apply mul_ne_zero hn (pow_ne_zero 2 hy)
  change (f.d^2 - 4*f.c*f.e)*y^2 = 0
  linear_combination (f.c*x + f.d*y) * hu - f.c * hv

theorem centered_iff_stationary {g : Fin 4 → Orbit.Small K} {B : Mat K}
    (hg : ∀ i, (g i).det = 1) (hs : Smooth B) :
    Centered (transform g B) ↔ ∀ i, Stationary (quarticOf B i) (g i 0 0) (g i 0 1) := by
  constructor
  · intro hc i
    obtain ⟨ha,hb⟩ := aligned_of_centered hc i
    let u := dx (quarticOf B i) (g i 0 0) (g i 0 1)
    let v := dy (quarticOf B i) (g i 0 0) (g i 0 1)
    have hx : dx (quarticOf (transform g B) i) 1 0 = 0 := by simp [dx,ha]
    have hy : dy (quarticOf (transform g B) i) 1 0 = 0 := by simp [dy,hb]
    have h₁ : u * g i 0 0 + v * g i 0 1 = 0 := by
      simpa [sub₀,sub₁,hx,hy] using differential_transform hg B i 1 0 1 0
    have h₂ : u * g i 1 0 + v * g i 1 1 = 0 := by
      simpa [sub₀,sub₁,hx,hy] using differential_transform hg B i 1 0 0 1
    have hd := hg i
    rw [Matrix.det_fin_two] at hd
    change u = 0 ∧ v = 0
    constructor
    · linear_combination g i 1 1 * h₁ - g i 0 1 * h₂ - u * hd
    · linear_combination g i 0 0 * h₂ - g i 1 0 * h₁ - v * hd
  · intro h
    exact centered_of_aligned (aligned_of_rows (two_ne_zero hs) hg h) (smooth_transform hg hs)

/-- The stationary equation cuts out a single projective point. -/
theorem stationary_iff {B : Mat K} (hs : Smooth B)
    {g : Fin 4 → Orbit.Small K} (hg : ∀ i, (g i).det = 1) (hc : Centered (transform g B))
    {i : Fin 4} {x y : K} :
    Stationary (quarticOf B i) x y ↔ g i 0 0 * y = g i 0 1 * x := by
  let u := g i 1 1 * x - g i 1 0 * y
  let v := g i 0 0 * y - g i 0 1 * x
  have hd := hg i
  rw [Matrix.det_fin_two] at hd
  have hx : sub₀ (g i) u v = x := by
    unfold sub₀ u v
    linear_combination x * hd
  have hy : sub₁ (g i) u v = y := by
    unfold sub₁ u v
    linear_combination y * hd
  constructor
  · intro h
    have hr : Stationary (quarticOf B i) (sub₀ (g i) u v) (sub₁ (g i) u v) := by
      rwa [hx,hy]
    exact sub_eq_zero.mp (stationary_centered hc (smooth_transform hg hs) (stationary_forward hg hr))
  · intro h
    have hv : v = 0 := sub_eq_zero.mpr h
    have hr := (centered_iff_stationary hg hs).mp hc i
    rw [← hx, ← hy, hv]
    simp only [sub₀,sub₁,mul_zero,add_zero]
    constructor
    · unfold dx
      have e := hr.1
      unfold dx at e
      linear_combination u^3 * e
    · unfold dy
      have e := hr.2
      unfold dy at e
      linear_combination u^3 * e

theorem flag_unique {B : Mat K} (hs : Smooth B)
    {g f : Fin 4 → Orbit.Small K} (hg : ∀ i, (g i).det = 1) (hf : ∀ i, (f i).det = 1)
    (hc : Centered (transform g B)) (hd : Centered (transform f B)) (i : Fin 4) :
    g i 0 0 * f i 0 1 = g i 0 1 * f i 0 0 :=
  (stationary_iff hs hg hc).mp ((centered_iff_stationary hf hs).mp hd i)

theorem centered_factorization {B : Mat K} (h : Centered B) (i : Fin 4) (x y : K) :
    QuarticGap.eval (quarticOf B i) x y =
      y^2 * ((quarticOf B i).c*x^2 + (quarticOf B i).d*x*y + (quarticOf B i).e*y^2) := by
  obtain ⟨ha,hb⟩ := aligned_of_centered h i
  rw [QuarticGap.eval, ha,hb]
  ring

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.stationary_iff
#print axioms TwoMarked.SingularFlags.flag_unique
