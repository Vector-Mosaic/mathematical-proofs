import ProjectionSwap
import PackingChord

/-!
# One short equation, one retained mark, one orbit per label

Write the centered polynomial as T⁴ − u T²/2 − 4v T + w using
the *dilated* input coordinates. The retained point and the coefficient
A₄ on the integral short equation are given by 3u, 108v and
−27(u²/4 + 12w), after undoing the corresponding powers of the common
dilation. Substituting the point gives A₆. This avoids choosing an
isomorphism of abstract curves, even at j = 0 or 1728.
-/

noncomputable section
namespace TwoMarked.Projection
open Orbit Packing

def scaled (M : ℚ) (x : Label) : Data ℚ :=
  dilate M ((x.1:ℚ),x.2.1,x.2.2.1,x.2.2.2)

theorem scaled_delta (M : ℚ) (x : Label) :
    (weier (M*x.1) (M^3*x.2.1) (M^2*x.2.2.1) (M^2*x.2.2.2)).Δ = M^12 * (model x).Δ := by
  simp only [model, third, weier, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

variable {B D : Mat ℚ} {M : ℚ} {x y : Label}

theorem scaled_regular (hM : M ≠ 0) (hx : (model x).Δ ≠ 0) (hr : ¬ UpperBound.Repeated x) :
    (weier (M*x.1) (M^3*x.2.1) (M^2*x.2.2.1) (M^2*x.2.2.2)).Δ ≠ 0 ∧
    M^2*x.2.2.1 + 2*(M^2*x.2.2.2) ≠ 0 ∧ M^2*x.2.2.2 + 2*(M^2*x.2.2.1) ≠ 0 := by
  rw [scaled_delta]
  simp only [UpperBound.Repeated, third, not_or] at hr
  have h₁ : x.2.2.1 + 2*x.2.2.2 ≠ 0 := by omega
  have h₂ : x.2.2.2 + 2*x.2.2.1 ≠ 0 := by omega
  refine ⟨mul_ne_zero (pow_ne_zero 12 hM) (by exact_mod_cast hx), ?_, ?_⟩
  · rw [mul_left_comm (2:ℚ), ← mul_add]
    exact mul_ne_zero (pow_ne_zero 2 hM) (by exact_mod_cast h₁)
  · rw [mul_left_comm (2:ℚ), ← mul_add]
    exact mul_ne_zero (pow_ne_zero 2 hM) (by exact_mod_cast h₂)

theorem scaled_flat_label (i : Fin 2) (hM : M ≠ 0)
    (hx : (model x).Δ ≠ 0) (hr : ¬ UpperBound.Repeated x)
    (hb : label B = scaled M x) :
    label (flat i B) = (M*x.1, M^3*x.2.1, M^2*(root x i.castSucc), M^2*(root x i.rev.castSucc)) := by
  obtain ⟨hΔ,h₁,_⟩ := scaled_regular hM hx hr
  rw [flat_label i hb hΔ h₁]
  fin_cases i <;> rfl

theorem read_u (M : ℚ) (x : Label) (i : Fin 2) :
    M^2 * (mark x i.castSucc).1 = 3 * coordU (M*x.1) (M^2*root x i.castSucc) := by
  simp only [mark_eq, markedPoint, coordU]
  push_cast
  ring

theorem read_v (M : ℚ) (x : Label) (i : Fin 2) :
    M^3 * (mark x i.castSucc).2 = 108 * coordV (M*x.1) (M^3*x.2.1) (M^2*root x i.castSucc) := by
  simp only [mark_eq, markedPoint, coordV]
  push_cast
  ring

theorem read_w (M : ℚ) (x : Label) (i : Fin 2) :
    M^4 * (Division.coeff x).1 = -27 * (coordU (M*x.1) (M^2*root x i.castSucc)^2/4 +
      12 * coordW (M*x.1) (M^3*x.2.1) (M^2*root x i.castSucc) (M^2*root x i.rev.castSucc)) := by
  fin_cases i <;>
    simp [Division.coeff, model, third, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, root, Fin.rev, coordU, coordW] <;> ring

/-- The short equation and the retained mark are determined without
any choice of sign. -/
theorem recover_mark (i : Fin 2) (hM : M ≠ 0)
    (hx : (model x).Δ ≠ 0) (hr : ¬ UpperBound.Repeated x)
    (hy : (model y).Δ ≠ 0) (hs : ¬ UpperBound.Repeated y)
    (hb : label B = scaled M x) (hd : label D = scaled M y)
    (he : form i B = form i D) :
    Division.coeff x = Division.coeff y ∧ mark x i.castSucc = mark y i.castSucc := by
  obtain ⟨hu,hv,hw⟩ := recover_center (scaled_flat_label i hM hx hr hb)
    (scaled_flat_label i hM hy hs hd) he
  have hp : mark x i.castSucc = mark y i.castSucc := by
    apply Prod.ext
    · apply Int.cast_injective (α := ℚ)
      apply mul_left_cancel₀ (pow_ne_zero 2 hM)
      rw [read_u, read_u, hu]
    · apply Int.cast_injective (α := ℚ)
      apply mul_left_cancel₀ (pow_ne_zero 3 hM)
      rw [read_v, read_v, hv]
  have h₁ : (Division.coeff x).1 = (Division.coeff y).1 := by
    apply Int.cast_injective (α := ℚ)
    apply mul_left_cancel₀ (pow_ne_zero 4 hM)
    rw [read_w M x i, read_w M y i, hu, hw]
  refine ⟨Prod.ext h₁ ?_,hp⟩
  have h := mark_equation x i.castSucc
  rw [hp, h₁, mark_equation y] at h
  exact (add_left_cancel h).symm

/-- With the label fixed, the projection identifies at most one rational
orbit. No assertion of uniqueness of integral representatives is needed. -/
theorem recover_rational (i : Fin 2) (hM : M ≠ 0)
    (hx : (model x).Δ ≠ 0) (hr : ¬ UpperBound.Repeated x)
    (hb : label B = scaled M x) (hd : label D = scaled M x)
    (he : form i B = form i D) :
    ∃ g : G ℚ, g • B = D := by
  obtain ⟨hΔ,h₁,h₂⟩ := scaled_regular hM hx hr
  exact recover_orbit i hb hd hΔ h₁ h₂ he

abbrev rational (A : Mat ℤ) : Mat ℚ := (Int.castRingHom ℚ).mapMatrix A

theorem rational_form (i : Fin 2) {A C : Mat ℤ} (he : form i A = form i C) :
    form i (rational A) = form i (rational C) := by
  funext c
  rw [rational, rational, ← map_form, ← map_form, he]

theorem recover_fibre (i : Fin 2) {j : Fin 3} {A C : Mat ℤ} (hM : M ≠ 0)
    (hx : (model x).Δ ≠ 0) (hr : ¬ UpperBound.Repeated x)
    (hy : (model y).Δ ≠ 0) (hs : ¬ UpperBound.Repeated y)
    (ha : label (rational A) = scaled M x) (hc : label (rational C) = scaled M y)
    (he : form i A = form i C)
    (hij : i.castSucc ≠ j) (hp : mark x j = mark y j) :
    x = y ∧ ∃ g : G ℚ, g • rational A = rational C := by
  have hf := rational_form i he
  have hu := (recover_mark i hM hx hr hy hs ha hc hf).2
  have ht := recover_marks hij (mark_distinct hr hij) hu hp
  subst y
  exact ⟨rfl, recover_rational i hM hx hr ha hc hf⟩

end TwoMarked.Projection

#print axioms TwoMarked.Projection.recover_mark
#print axioms TwoMarked.Projection.recover_fibre

