import MNSum
import MSecond
import MRReindex

/-!
# Identification with the second expansion

After exchanging the two indices, write the Jacobi modulus as a squarefree
part times a square. The square supplies the coprimality restriction in
the regularized character series, even at primes of the squarefree part.
-/

noncomputable section
namespace PrimeTwists.Moment

open scoped Classical

variable (E : ShortCurve) (M : ℕ) [NeZero M] {z t : ℂ}

private theorem character_fibre (ψ : DirichletCharacter ℂ M) (r k : ℕ)
    (hw : 1 < (1+t-z).re) :
    ((1+t-z)-1) * (if Squarefree k then
      ∑' d, characterTerm E M ψ z t (d, k*r^2) else 0) = tailTerm E M ψ r k z t := by
  have hcop : (k*r^2).Coprime M ↔ (k*r).Coprime M := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2),
      Nat.coprime_mul_iff_left]
  rw [tailTerm]
  by_cases h : Squarefree k ∧ (k*r).Coprime M ∧ r ≠ 0
  · rw [dite_eq_left h]
    let : NeZero k := ⟨h.1.ne_zero⟩
    have hkr : (k*r^2).Coprime M ∧ k*r^2 ≠ 0 :=
      ⟨hcop.mpr h.2.1, mul_ne_zero h.1.ne_zero (pow_ne_zero _ h.2.2)⟩
    rw [ite_eq_left h.1]
    simp only [characterTerm, ite_eq_left hkr]
    rw [tsum_mul_left, mul_left_comm, outer_sum ψ h.1 h.2.2 hw]
  · rw [dite_eq_right h]
    by_cases hk : Squarefree k
    · have hn : ¬ ((k*r^2).Coprime M ∧ k*r^2 ≠ 0) := by
        intro hc
        exact h ⟨hk, hcop.mp hc.1, fun hr => hc.2 (by simp [hr])⟩
      simp only [ite_eq_left hk, characterTerm, ite_eq_right hn, tsum_zero, mul_zero]
    · rw [ite_eq_right hk, mul_zero]

private theorem character_regularized (ψ : DirichletCharacter ℂ M)
    (hz : 1 < z.re) (ht : -(1/8) ≤ t.re) (hw : 1 < (1+t-z).re) :
    ((1+t-z)-1) * (∑' p, characterTerm E M ψ z t p) = innerN E M ψ z t := by
  have hs := summable_characterTerm E M ψ hz ht hw
  have hswap : (∑' p, characterTerm E M ψ z t p) =
      ∑' n, ∑' d, characterTerm E M ψ z t (d,n) := by
    rw [hs.tsum_prod]
    exact (Summable.tsum_comm (f := fun d n => characterTerm E M ψ z t (d,n)) hs).symm
  have hn : Summable (fun n => ∑' d, characterTerm E M ψ z t (d,n)) := hs.prod_symm.prod
  have h0 : (∑' d, characterTerm E M ψ z t (d,0)) = 0 := by simp [characterTerm]
  rw [hswap, sum_squarefree h0 hn, innerN, ← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [← tsum_mul_left]
  exact tsum_congr fun k => character_fibre E M ψ r k hw

/-- The second expansion agrees with the absolutely convergent double
series in the initial right half-plane. -/
theorem raw_second (h8 : 8 ∣ M)
    (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    raw E M z t = secondSide E M z t := by
  have hw : 1 < (1+t-z).re := by simp; linarith
  have hz₁ : 1 < z.re := by linarith
  have ht₁ : -(1/8) ≤ t.re := by linarith
  have hf (ψ : DirichletCharacter ℂ M) (_ : ψ ∈ Finset.univ) :
      Summable (fun p => (if ψ^2 = 1 then (1:ℂ) else 0) * characterTerm E M ψ z t p) :=
    (summable_characterTerm E M ψ hz₁ ht₁ hw).mul_left _
  have hsum : rawSeries E M z t =
      ∑ ψ : DirichletCharacter ℂ M, (if ψ^2 = 1 then (1:ℂ) else 0) *
        ∑' p, characterTerm E M ψ z t p := by
    unfold rawSeries
    rw [← (summable_raw E M h8 hz hz' ht).tsum_prod]
    simp_rw [raw_character_sum]
    rw [Summable.tsum_finsetSum hf]
    simp_rw [tsum_mul_left]
  rw [raw, secondSide, hsum, mul_assoc, Finset.mul_sum]
  apply congrArg (secondFactor E M z t * ·)
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [mul_left_comm, character_regularized E M ψ hz₁ ht₁ hw]

#print axioms raw_second

end PrimeTwists.Moment
