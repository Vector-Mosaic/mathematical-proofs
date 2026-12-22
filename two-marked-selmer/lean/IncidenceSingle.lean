import IncidenceCurves
import TransferenceOrbit

/-!
# Exceptional tensors and exceptional reductions

For a tensor outside a fixed exceptional locus only a bounded number of
large primes can occur. This part of the proof only reverses the order
of summation. No uniform bound on the number of flags in that locus is
used here.
-/

noncomputable section
namespace TwoMarked.Incidence.Chart
open Finset Filter Flags Transference Orbit
open scoped Classical

def atPrime (B : Tensor) (p : ℕ) : Prop :=
  ∃ x : Flag p, Balanced x ∧ B ∈ A x

private theorem points_to_primes (r : ℝ) (E : Finset Tensor) (P : Finset ℕ)
    (D : ℕ) (hr : 1 ≤ r)
    (h : ∀ B ∈ cube 16 ⌊r⌋₊, B ∉ E → (P.filter (atPrime B)).card ≤ D) :
    (∑ p ∈ P, (((cube 16 ⌊r⌋₊).filter fun B => B ∉ E ∧ atPrime B p).card : ℝ))
      ≤ (D : ℝ) * 3^16 * r^16 := by
  let S := cube 16 ⌊r⌋₊
  have e : (∑ p ∈ P, ((S.filter fun B => B ∉ E ∧ atPrime B p).card : ℝ)) =
      ∑ B ∈ S, ((P.filter fun p => B ∉ E ∧ atPrime B p).card : ℝ) := by
    simp only [← sum_boole]
    rw [sum_comm]
  rw [e]
  have hc : (S.card : ℝ) ≤ (3*r)^16 := by
    unfold S
    rw [card_cube]
    push_cast
    gcongr
    linarith [Nat.floor_le (show 0 ≤ r by linarith)]
  calc
    _ ≤ ∑ _B ∈ S, (D : ℝ) := by
      refine sum_le_sum fun B hB => ?_
      by_cases he : B ∈ E
      · simp [he]
      simpa only [he, not_false_eq_true, true_and] using
        (Nat.cast_le.mpr (h B hB he) : ((P.filter (atPrime B)).card : ℝ) ≤ D)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      calc
        _ ≤ (D:ℝ) * (3*r)^16 := by gcongr
        _ = _ := by ring

theorem single_cover {E : Finset Tensor} {P : Finset ℕ} {r K : ℝ} {D : ℕ}
    (hr : 1 ≤ r) (hP : ∀ p ∈ P, p.Prime)
    (he : (E.card : ℝ) ≤ K * r^13 * r^((1:ℝ)/35976))
    (hk : (D:ℝ)*3^16 ≤ K)
    (h : ∀ B ∈ cube 16 ⌊r⌋₊, B ∉ E → (P.filter (atPrime B)).card ≤ D) :
    ∃ s : Cover P r (1/35976) K 13, captured s
      (fun p => singleBox r p (balancedFlags p)) := by
  let F := fun p => (cube 16 ⌊r⌋₊).filter fun B => B ∉ E ∧ atPrime B p
  refine ⟨⟨E,F,he,(points_to_primes r E P D hr h).trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right hk (by positivity)
  intro p hp B hB
  let _ : Fact p.Prime := ⟨hP p hp⟩
  by_cases hb : B ∈ E
  · exact mem_union_left _ hb
  obtain ⟨ht,_,x,hx⟩ := mem_filter.mp hB
  obtain ⟨hb',ha⟩ := mem_filter.mp hx
  exact mem_union_right _ (mem_filter.mpr ⟨ht,hb,x,mem_balancedFlags.mp hb',ha⟩)

end TwoMarked.Incidence.Chart

#print axioms TwoMarked.Incidence.Chart.single_cover
