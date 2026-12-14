import MDEuler
import MRReindex
import MNSum

/-!
# The first expansion on the common half-plane

Group the twisting indices by squarefree kernel and apply the completed
Euler identity to each kernel separately.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) (M : ℕ) [NeZero M] {b : ℕ} {z t : ℂ}

private def row (z t : ℂ) (d : ℕ) := ∑' n, rawTerm E M z t d n

private theorem row_formula (b r : ℕ) (z t : ℂ) :
    row E M z t (b*r^2) = weight M (b*r^2) * ((b*r^2:ℕ):ℂ)^(-(1+t-z)) * nSum E M b r z t := by
  rw [row, nSum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [rawTerm]
  split <;> simp

private theorem row_zero (h8 : 8 ∣ M) (z t : ℂ) : row E M z t 0 = 0 := by
  have h8' := Nat.le_of_dvd (NeZero.pos M) h8
  have hc : ¬ Nat.Coprime 0 M := by simp; omega
  simpa [weight_eq_zero hc] using row_formula E M 0 1 z t

private theorem row_bad {r : ℕ} (h : ¬ r.Coprime M) (b : ℕ) (z t : ℂ) :
    row E M z t (b*r^2) = 0 := by
  have hc : ¬(b*r^2).Coprime M := by
    intro hc
    exact h (hc.of_dvd_left ((dvd_pow_self r two_ne_zero).trans (dvd_mul_left _ _)))
  rw [row_formula, weight_eq_zero hc, zero_mul, zero_mul]

private theorem row_restore (h8 : 8 ∣ M) (hb : active M b) (hz : 10 < z.re)
    (ht : 70 < t.re) (r : ℕ) :
    row E M z t (b*r^2) =
      weight M b * (b:ℂ)^(-(1+t-z)) * nSum E M b 1 z t * rPart E M b z t r := by
  by_cases hr : r = 0
  · simp [hr, rPart, row_zero E M h8]
  by_cases hc : r.Coprime M
  · rw [row_formula, weight_mul_sq b hc, moment_nat_mul_cpow,
      restore_factor E M b h8 hb hr hc hz ht, rPart, ite_eq_left ⟨hc,hr⟩]
    have he : ((r^2 : ℕ):ℂ)^(-(1+t-z)) = (r:ℂ)^(-(2+2*t-2*z)) := by
      rw [show 1+t-z = 1+(t-z) by ring, moment_sq_cpow]
      ring_nf
    rw [he]
    ring
  · simp [row_bad E M hc, rPart, hc]

private theorem row_inactive (hh : ¬active M b) (r : ℕ) (z t : ℂ) :
    (if Squarefree b then row E M z t (b*r^2) else 0) = 0 := by
  split
  · next h =>
    by_cases hc : r.Coprime M
    · have hw : weight M b = 0 := by by_contra hw; exact hh ⟨h,hw⟩
      rw [row_formula, weight_mul_sq b hc, hw, zero_mul, zero_mul]
    exact row_bad E M hc b z t
  · rfl

variable {E M} {G : ℕ → ℂ → ℂ} {ε : ℤˣ}

private theorem grouped (hN : conductor E ∣ M) (h8 : 8 ∣ M) (hG : Completions E M ε G)
    (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) (b : ℕ) :
    arch E z * (∑' r : ℕ, if Squarefree b then row E M z t (b*r^2) else 0) =
      omitEuler E M z * zetaAway M (shift z t) * firstSummand E M G z t b := by
  by_cases hb : active M b
  · have hb₀ : (b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne_zero
    have hp : (b:ℂ)^(-(1+t-z)) = (b:ℂ)^(-(1+t)) * (b:ℂ)^z := by
      rw [← Complex.cpow_add _ _ hb₀, neg_sub, sub_eq_add_neg, add_comm z]
    have hf : G b z = (b:ℂ)^z * arch E z * twistSeries E b z := hG.agree b hb z hz
    simp_rw [ite_eq_left hb.1, row_restore E M h8 hb hz ht]
    rw [tsum_mul_left, mul_assoc (weight M b * _), complete_factors E M b hN h8 hb hz hz' ht,
      firstSummand, ite_eq_left hb, hf, hp]
    ring
  · simp_rw [row_inactive E M hb]
    simp [firstSummand, hb]

private theorem group_rows (h8 : 8 ∣ M) (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    rawSeries E M z t = ∑' b : ℕ, ∑' r : ℕ, if Squarefree b then row E M z t (b*r^2) else 0 := by
  change (∑' d, row E M z t d) = _
  have hs : Summable (row E M z t) := by
    unfold row
    exact (summable_raw E M h8 hz hz' ht).prod
  have h0 := row_zero E M h8 z t
  exact (sum_squarefree h0 hs).trans (Summable.tsum_comm
    (f := fun r b : ℕ => if Squarefree b then row E M z t (b*r^2) else 0)
    (summable_squarefree h0 hs)).symm

theorem first_raw (hN : conductor E ∣ M) (h8 : 8 ∣ M) (hG : Completions E M ε G)
    (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    firstSide E M G z t = raw E M z t := by
  have he : arch E z * rawSeries E M z t =
      omitEuler E M z * zetaAway M (shift z t) * ∑' b, firstSummand E M G z t b := by
    rw [group_rows h8 hz hz' ht, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr (grouped hN h8 hG hz hz' ht)
  unfold raw secondFactor firstSide firstFactor
  rw [show (2+2*t-2*z) = shift z t from rfl]
  linear_combination -(t+z) * Complex.exp (z^2) * omitEuler E M (-z) * zetaAway M (2+2*t+2*z) *
    ((1+t-z)-1) * he

#print axioms first_raw

end PrimeTwists.Moment
