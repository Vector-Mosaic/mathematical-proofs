import ComparisonLabelCell
import ComparisonAdelic

/-! # The adelic tests for a single residue class

At the strict prime q the first quartic has to have a root. For q = 0
there is no strict prime. An auxiliary hit takes the opposite test at
a split-good label. Both weights are the reciprocal of the actual number
of transformation choices on integral tensors passing their tests. -/

noncomputable section
open MeasureTheory
open scoped Classical TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor
open LocalLift Coverage

variable {m : ℕ} (u : Quad m) (q : ℕ)

def accept (q p : ℕ) (r : Prop) := p = q → r

def tests : Tests Index := fun p _ =>
  { density := 1 / ((p^(m.factorization p) : ℕ) : ℝ)^4
    weight := finiteWeight (labelMask u p) (accept q p)
    hit := {z | z ∈ splitMask p ∧ ¬ HasRoot (padicMatrix z)} }

variable (p : ℕ) [hp : Fact p.Prime]

theorem valid_weight :
    Valid (PadicBox.μ p Index) (tests u q p).weight :=
  finiteWeight_valid _ (mask_clopen u p) _

theorem hit_eq :
    (tests u q p).hit.indicator (tests u q p).weight =
    finiteWeight (labelMask u p ∩ splitMask p) (fun r => accept q p r ∧ ¬ r) := by
  funext z
  by_cases hz : z ∈ (tests u q p).hit
  · rw [Set.indicator_of_mem hz]
    change z ∈ splitMask p ∧ ¬ HasRoot (padicMatrix z) at hz
    simp [tests,finiteWeight,hz.1,hz.2]
  · rw [Set.indicator_of_notMem hz]
    unfold finiteWeight
    split
    next h => exact (hz ⟨h.2.1.2,h.2.2.2.2⟩).elim
    next => rfl

theorem valid_hit :
    Valid (PadicBox.μ p Index) ((tests u q p).hit.indicator (tests u q p).weight) := by
  rw [hit_eq]
  exact finiteWeight_valid _ ((mask_clopen u p).inter (split_mask_clopen p)) _

theorem density_pos : 0 < (tests u q p).density := by
  have := hp.out.pos
  change 0 < 1 / ((p^(m.factorization p) : ℕ) : ℝ)^4
  positivity

theorem density_one_of_not_dvd (h : ¬ p ∣ m) : (tests u q p).density = 1 := by
  simp [tests,Nat.factorization_eq_zero_of_not_dvd h]

variable [NeZero m]

theorem density_one (h : m < p) : (tests u q p).density = 1 :=
  density_one_of_not_dvd u q p (fun hd => h.not_ge (Nat.le_of_dvd (NeZero.pos m) hd))

theorem local_of_charts {P : ℕ} (hP : 3 ≤ P) (hm : m ≤ P)
    (hc : ∀ (p : ℕ) [Fact p.Prime],
      Charts (PadicBox.μ p Index) (tests u q p).weight (tests u q p).density q p) :
    LocalInput (tests u q) P q :=
  ⟨hP, density_pos u q,fun p _ hp => density_one u q p (hm.trans_lt hp),
    valid_weight u q,hc⟩

theorem tests_density {P : ℕ} (hm : m ≤ P) :
    labelDensity (tests u q) P = 1 / (m:ℝ)^4 := by
  have hsub : m.factorization.support ⊆ (P+1).primesBelow := by
    intro a ha
    rw [Nat.support_factorization, Nat.mem_primeFactors] at ha
    exact Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (NeZero.pos m) ha.2.1).trans hm),ha.1⟩
  have hprod : ∏ a ∈ (P+1).primesBelow, a^m.factorization a = m := by
    rw [← Finset.prod_subset hsub]
    · exact Nat.prod_factorization_pow_eq_self (NeZero.ne m)
    intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha, pow_zero]
  unfold labelDensity
  calc
    _ = ∏ a ∈ (P+1).primesBelow, 1 / ((a^m.factorization a : ℕ) : ℝ)^4 := by
      refine Finset.prod_congr rfl (fun a ha => ?_)
      have : Fact a.Prime := ⟨(Nat.mem_primesBelow.mp ha).2⟩
      exact density_prime (tests u q)
    _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow,
                     ← Nat.cast_prod,hprod]

#print axioms tests_density
#print axioms valid_hit
#print axioms local_of_charts

end TwoMarked.Comparison.Tensor
