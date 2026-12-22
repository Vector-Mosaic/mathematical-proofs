import PackingLabels

/-! # The three ordered points on the short model

Any two distinct abscissas determine the original label, including the
position of the omitted third root. -/

noncomputable section
namespace TwoMarked.Packing
open Division

def thirdPoint (x : Label) := markedPoint x (TwoMarked.third x)

def mark (x : Label) (i : Fin 3) := ![first x, second x, thirdPoint x] i

def root (x : Label) (i : Fin 3) : ℤ := ![x.2.2.1, x.2.2.2, TwoMarked.third x] i

theorem mark_eq (x : Label) (i : Fin 3) : mark x i = markedPoint x (root x i) := by
  fin_cases i <;> rfl

theorem mark_mem (x : Label) (i : Fin 3) :
    root x i = x.2.2.1 ∨ root x i = x.2.2.2 ∨ root x i = third x := by
  fin_cases i <;> simp [root]

theorem third_eq (x : Label) :
    (thirdPoint x).2^2 = (thirdPoint x).1^3 + (coeff x).1*(thirdPoint x).1 + (coeff x).2 := by
  simp only [thirdPoint, markedPoint, coeff, model, third, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem mark_equation (x : Label) (i : Fin 3) :
    (mark x i).2^2 = (mark x i).1^3 + (coeff x).1*(mark x i).1 + (coeff x).2 := by
  fin_cases i
  · exact first_eq x
  · exact second_eq x
  · exact third_eq x

theorem mark_size {x : Label} {N : ℕ} (hx : x ∈ below Set.univ N) (i : Fin 3) :
    |((mark x i).1:ℝ)| ≤ (40*(Nat.nthRoot 12 N:ℝ))^2 ∧
    |((mark x i).2:ℝ)| ≤ (40*(Nat.nthRoot 12 N:ℝ))^3 := by
  have hf := below_size hx
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := mem_family.mp hf
  have hr : (root x i).natAbs ≤ (2 * Nat.nthRoot 12 N)^2 := by
    rcases mark_mem x i with h|h|h <;> rw [h] <;> assumption
  obtain ⟨hz,hu⟩ := point_size hf _ hr
  rw [mark_eq]
  exact ⟨lifted_size hz (by decide), lifted_size hu (by decide)⟩

theorem mark_distinct {x : Label} (hx : ¬ UpperBound.Repeated x)
    {i j : Fin 3} (hij : i ≠ j) : (mark x i).1 ≠ (mark x j).1 := by
  rw [mark_eq, mark_eq]
  have hr : root x i ≠ root x j := by
    unfold UpperBound.Repeated at hx
    fin_cases i <;> fin_cases j <;> simp [root] at hij ⊢ <;> tauto
  dsimp [markedPoint]
  omega

private theorem roots_recover {x y : Label} {i j : Fin 3} (hij : i ≠ j)
    (hi : root x i = root y i) (hj : root x j = root y j) :
    x.2.2 = y.2.2 := by
  apply Prod.ext
  all_goals fin_cases i <;> fin_cases j <;> simp [root,third] at hij hi hj <;> omega

theorem recover_marks {x y : Label} {i j : Fin 3} (hij : i ≠ j)
    (hd : (mark x i).1 ≠ (mark x j).1)
    (hp : mark x i = mark y i) (hq : mark x j = mark y j) : x = y := by
  have chord (w : Label) :
      3 * w.1 * ((mark w i).1-(mark w j).1) = (mark w i).2-(mark w j).2 := by
    rw [mark_eq, mark_eq]
    dsimp [markedPoint]
    ring
  have hy := chord y
  rw [← hp, ← hq, ← chord x] at hy
  have ha : x.1 = y.1 := by
    have := mul_right_cancel₀ (sub_ne_zero.mpr hd) hy
    omega
  simp only [mark_eq, markedPoint, Prod.mk.injEq, ← ha] at hp hq
  have hi : root x i = root y i := by omega
  have hj : root x j = root y j := by omega
  rw [← hi] at hp
  exact Prod.ext ha (Prod.ext (by omega) (roots_recover hij hi hj))

end TwoMarked.Packing
