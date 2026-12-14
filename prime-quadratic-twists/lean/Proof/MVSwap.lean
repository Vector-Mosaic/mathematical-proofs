import MPReflect
import GQTerm
import MACoeff
import MUVariable

/-!
# Interchanging the squarefree and dual Dirichlet indices

On the overlap of the two regions the squarefree series converges
absolutely even with the constant weight D. The remaining factor is a
convergent Dirichlet series in the dual index, giving a product majorant.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

private def farPair (E : ShortCurve) (r : ℕ) (A w t : ℂ) (h : ℕ → ℕ → ℂ)
    (k l : ℕ) : ℂ :=
  if l = 0 then 0 else A * (l : ℂ)^(w-1) *
    (if Squarefree k then modified E t (k*r^2) * h l k * (k : ℂ)^(-(3/2+t)) else 0)

private theorem summable_farPair (E : ShortCurve) (r : ℕ) (A : ℂ) {w t : ℂ}
    (hw : w.re < -3/2) (ht : 2 < t.re) {h : ℕ → ℕ → ℂ} {D : ℝ} (hD : 0 < D)
    (hbd : ∀ l : ℕ, 0 < l → ∀ k, ‖h l k‖ ≤ D) :
    Summable (fun p : ℕ × ℕ => farPair E r A w t h p.1 p.2) := by
  have hk := (Adjusted.summable E r hD (h := fun _ => (D : ℂ))
    (fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]) ht).norm
  have hl : Summable (fun l : ℕ => ‖A * (l : ℂ)^(w-1)‖) := by
    have h₁ : 1 < (1-w).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    simpa only [one_div, ← Complex.cpow_neg, neg_sub] using
      ((Complex.summable_one_div_nat_cpow.mpr h₁).mul_left A).norm
  refine Summable.of_norm_bounded
    (hk.mul_of_nonneg hl (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) ?_
  rintro ⟨k,l⟩
  by_cases h0 : l = 0
  · rw [farPair, ite_eq_left h0, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [farPair, ite_eq_right h0, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  split
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbd l (Nat.pos_of_ne_zero h0) k) (norm_nonneg _))
      (norm_nonneg _)
  · exact le_rfl


/-- At a fixed character and square part, the two orders of summation
agree on the overlap. Only positive dual indices use the phase bound. -/
theorem far_swap (E : ShortCurve) {M r : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
    [NeZero ψ.conductor] (h8 : 8 ∣ M) (hr : 0 < r) {z t : ℂ}
    (hz : z.re = 12) (ht : t ∈ farT z) (hn : t ∈ nearT z)
    {h : ℕ → ℕ → ℂ} {D : ℝ} (hD : 0 < D)
    (hbd : ∀ l : ℕ, 0 < l → ∀ k, ‖h l k‖ ≤ D)
    (hphase : ∀ l : ℕ, 0 < l → ∀ (k : ℕ) [NeZero k], Squarefree k →
      h l k = if (k*r).Coprime M then phase ψ k r l (1+t-z) else 0) :
    (∑' k : ℕ, tailTerm E M ψ r k z t) =
    ∑' l : ℕ, if l = 0 then 0 else
      (ψ.conductor : ℂ)^(1/2-(1+t-z)) * (r : ℂ)^(-(2+2*z)) * (l : ℂ)^((1+t-z)-1) *
        ∑' k : ℕ, if Squarefree k then
          modified E t (k*r^2) * h l k * (k : ℂ)^(-(3/2+t)) else 0 := by
  let A := (ψ.conductor : ℂ)^(1/2-(1+t-z)) * (r : ℂ)^(-(2+2*z))
  let F := farPair E r A (1+t-z) t h
  have ht' : 2 < t.re := by
    have hw := hn.2
    rw [Complex.sub_re, Complex.add_re, Complex.one_re] at hw
    linarith
  have hs : Summable (fun p : ℕ × ℕ => F p.1 p.2) :=
    summable_farPair E r A ht.2 ht' hD hbd
  have hf (k : ℕ) : HasSum (F k) (tailTerm E M ψ r k z t) := by
    refine (far_term E ψ h8 hr.ne' hz ht k).congr_fun fun l => ?_
    by_cases hl : l = 0
    · simp [F, farPair, hl]
    by_cases hk : Squarefree k
    · let : NeZero k := ⟨hk.ne_zero⟩
      have he := hphase l (Nat.pos_of_ne_zero hl) k hk
      dsimp only [F, farPair, A]
      rw [ite_eq_right hl, ite_eq_left hk, he]
      by_cases hc : (k*r).Coprime M
      · rw [ite_eq_left hc, dite_eq_left ⟨hl,hk,hc⟩]
      · rw [ite_eq_right hc, dite_eq_right (fun hh => hc hh.2.2), mul_zero, zero_mul, mul_zero]
    · simp [F, farPair, hk]
  calc
    _ = ∑' k : ℕ, ∑' l : ℕ, F k l := tsum_congr fun k => (hf k).tsum_eq.symm
    _ = ∑' l : ℕ, ∑' k : ℕ, F k l := (Summable.tsum_comm (f := F) hs).symm
    _ = _ := by
      refine tsum_congr fun l => ?_
      by_cases hl : l = 0
      · simp [F, farPair, hl]
      · simp only [F, farPair, ite_eq_right hl, tsum_mul_left, A]

#print axioms far_swap


end PrimeTwists.Moment
