import Arithmetic
import UpperSquare
import Comparison

/-! # The non-strict upper bound

Only positive weights are used in passing from full to finite orbits here.
No local solubility or multiplicity estimate beyond the finite cutoff is
needed, including on representatives with exceptional reductions. -/

noncomputable section
open scoped Classical
open Finset Filter Topology
open TwoMarked.Comparison
namespace TwoMarked.UpperBound

variable {O C : Type}

/-- Rational classes outside the four marked possibilities have nonempty
integral fibres. Gluing identifies each fibre with independent local choices. -/
structure Ordinary (x : Label) (W : Window O C) : Prop where
  classify : Nonempty (Selmer.Sel₂ x ↪ Fin 4 ⊕ ↥W.classes)
  represented : ∀ c ∈ W.classes, (W.fibre c).Nonempty
  glue : ∀ c ∈ W.classes, ∀ o ∈ W.fibre c, Nonempty
    (↥(W.fibre c) ≃ ((p : ↥(W.support o)) → Fin (W.mult o p)))

namespace Ordinary

variable {W : Window O C} {x : Label}

theorem cardinal (h : Ordinary x W) : Selmer.order x ≤ 4 + W.classes.card := by
  obtain ⟨e⟩ := h.classify
  have he := Nat.card_le_card_of_injective _ e.injective
  rw [Nat.card_sum, Nat.card_fin, show Nat.card ↥W.classes = W.classes.card by simp [Nat.card_eq_fintype_card]] at he
  exact he

theorem fibre_le (h : Ordinary x W) (P : ℕ) {c : C} (hc : c ∈ W.classes)
    {o : O} (ho : o ∈ W.fibre c) :
    ((W.fibre c).card : ℝ)⁻¹ ≤ W.truncated P o := by
  obtain ⟨eqv⟩ := h.glue c hc o ho
  have he : (W.fibre c).card = W.before P o * W.missing P o := by
    have he := Fintype.card_congr eqv
    rw [Fintype.card_coe, Fintype.card_pi] at he
    simp only [Fintype.card_fin] at he
    rw [Window.before, Window.missing, Window.through, Window.late,
      prod_filter_mul_prod_filter_not, he]
    exact (prod_subtype (W.support o) (fun p => Iff.rfl) (W.mult o)).symm
  have hp : 0 < W.before P o * W.missing P o :=
    he ▸ card_pos.mpr (h.represented _ hc)
  unfold Window.truncated
  apply inv_anti₀ (by exact_mod_cast (Nat.pos_of_mul_pos_right hp))
  · rw [he]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hp)

theorem retained (h : Ordinary x W) (P : ℕ) :
    (Selmer.order x : ℝ) ≤ 4 + W.retained P := by
  have hcount : ∑ o ∈ W.raw, W.full o = (W.classes.card : ℝ) := by
    unfold Window.full
    rw [sum_comm]
    calc
      _ = ∑ _c ∈ W.classes, (1 : ℝ) := by
        refine sum_congr rfl (fun c hc => ?_)
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hp : ((W.fibre c).card : ℝ) ≠ 0 := by
          exact_mod_cast card_ne_zero.mpr (h.represented c hc)
        exact mul_inv_cancel₀ hp
      _ = _ := by simp
  have he : (Selmer.order x : ℝ) ≤ 4 + W.classes.card := by exact_mod_cast h.cardinal
  apply he.trans
  rw [← hcount]
  apply add_le_add_right
  apply sum_le_sum
  intro o ho
  have hp : 0 ≤ W.truncated P o := by unfold Window.truncated; positivity
  cases hw : W.owner o with
  | none => simpa [W.rejected hw] using hp
  | some c =>
    by_cases hc : c ∈ W.classes
    · simpa [Window.full, hw, sum_ite_eq, hc] using h.fibre_le P hc (mem_filter.mpr ⟨ho,hw⟩)
    · simpa [Window.full, hw, sum_ite_eq, hc] using hp

end Ordinary

/-- Averaging need not put a representative wholly in the cusp or wholly
in the main body. The nonnegative extra term accounts for omitted labels
and reducibles included in the main-body count. -/
structure Sieve (O C : Type) where
  window : ℕ → ℕ → Label → Window O C
  cusp : ℕ → ℕ → Label → O → ℝ
  extra : ℕ → ℕ → Label → ℝ

namespace Sieve

variable (s : Sieve O C)

def mainLabel (P N : ℕ) (x : Label) : ℝ :=
  (∑ o ∈ (s.window P N x).raw,
    (1 - s.cusp P N x o) * (s.window P N x).truncated P o) + s.extra P N x

def cuspLabel (P N : ℕ) (x : Label) : ℝ :=
  ∑ o ∈ (s.window P N x).raw, s.cusp P N x o

def main (P N : ℕ) : ℝ := avg (below Set.univ N) (s.mainLabel P N)
def cuspCount (P N : ℕ) : ℝ := avg (below Set.univ N) (s.cuspLabel P N)

structure Row (P N : ℕ) (x : Label) : Prop where
  averaged : ∀ o ∈ (s.window P N x).raw, s.cusp P N x o ∈ Set.Icc (0 : ℝ) 1
  extra_nonneg : 0 ≤ s.extra P N x
  ordinary : ¬ Reducible x → ¬ Repeated x → Ordinary x (s.window P N x)

/-- The inverse multiplicity is at most one even with the convention 0⁻¹ = 0. -/
lemma truncated_le (W : Window O C) (P : ℕ) (o : O) : W.truncated P o ≤ 1 := by
  unfold Window.truncated
  by_cases hz : W.before P o = 0
  · simp [hz]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz))

theorem row_bound {P N : ℕ} {x : Label} (h : s.Row P N x) :
    (Selmer.order x : ℝ) ≤ 4 + s.mainLabel P N x + s.cuspLabel P N x +
      contribution Reducible x + contribution (fun y => Repeated y ∧ ¬ Reducible y) x := by
  let W := s.window P N x
  have hR : W.retained P ≤ s.mainLabel P N x + s.cuspLabel P N x := by
    unfold mainLabel cuspLabel
    rw [add_right_comm, ← sum_add_distrib]
    apply le_add_of_le_of_nonneg _ h.extra_nonneg
    apply sum_le_sum
    intro o ho
    have hmul := mul_le_mul_of_nonneg_left (truncated_le W P o) (h.averaged o ho).1
    change W.truncated P o ≤ (1-s.cusp P N x o)*W.truncated P o + s.cusp P N x o
    linarith
  have hp : 0 ≤ W.retained P := by
    unfold Window.retained Window.truncated
    positivity
  unfold contribution
  by_cases hr : Reducible x
  · simp only [hr, ite_true, not_true_eq_false, and_false, ite_false]
    linarith
  by_cases he : Repeated x
  · simp only [hr, ite_false, he, not_false_eq_true, and_self, ite_true]
    linarith
  simp only [hr, ite_false, he, false_and, add_zero]
  have hc : (Selmer.order x : ℝ) ≤ 4 + W.retained P := (h.ordinary hr he).retained P
  linarith

theorem bound {P N : ℕ} (h : ∀ x ∈ below Set.univ N, s.Row P N x) :
    avg (below Set.univ N) (fun x => Selmer.order x) ≤
      4 + s.main P N + s.cuspCount P N +
      avg (below Set.univ N) (contribution Reducible) +
      avg (below Set.univ N) (contribution (fun x => Repeated x ∧ ¬ Reducible x)) := by
  let F := below Set.univ N
  have hsum := sum_le_sum (fun x hx => s.row_bound (h x hx))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hc : (F.card : ℝ)*4 / F.card ≤ 4 := by
    by_cases he : F.card = 0
    · simp [he]
    rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast he)]
  apply le_trans (div_le_div_of_nonneg_right hsum (show 0 ≤ (F.card : ℝ) by positivity))
  simp only [add_div, main, cuspCount, avg]
  gcongr

end Sieve

/-- All finite tests are non-strict. The finite main-body mass is supplied
through fixed congruence counts, with its local volume normalization.
The cusp estimate counts the selected irreducibles before weighting. -/
structure Inputs (O C : Type) where
  sieve : Sieve O C
  counts : ∀ᶠ P in atTop,
    FixedCounts (sieve.main P) (4 * volume P) ∧
    Tendsto (sieve.cuspCount P) atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∀ x ∈ below Set.univ N, sieve.Row P N x

theorem upper (h : Inputs O C) :
    Upper (fun N => avg (below Set.univ N) (fun x => Selmer.order x)) 12 := by
  have hv := (volume_limit.const_mul 4).const_add 4
  norm_num at hv
  intro b hb
  obtain ⟨P,⟨hm,hc,hr⟩,hP⟩ := (h.counts.and (hv.eventually (gt_mem_nhds hb))).exists
  have ht := (((hm.tendsto.const_add 4).add hc).add
    (reducible_zero square_input)).add (repeated_zero Arithmetic.cubic_input)
  simp only [add_zero] at ht
  filter_upwards [hr, ht.eventually (gt_mem_nhds hP)] with N hn hu
  exact (h.sieve.bound hn).trans_lt hu

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.upper
