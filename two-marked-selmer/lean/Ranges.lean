import Moving
import Comparison

/-! # From the four exceptional sets to the discarded tail

The small and intermediate estimates count *strict nonzero classes*, so
the constant term of the weight is charged separately to the elementary
label count. Above the second boundary the whole weight is counted.
The estimates may overlap at an endpoint. Nothing is subtracted twice.
-/

noncomputable section
open Filter Topology Finset TwoMarked.Exhaust TwoMarked.Comparison
open scoped Classical
namespace TwoMarked.Moving

def minor (N : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ N < p^84 ∧ p^2 ∣ (model x).Δ.natAbs ∧
      (p^50 ≤ N^9 ∨ p ∣ (model x).c₄.natAbs)

abbrev count (x : Label) := strict Selmer.order x

theorem split_tail {N : ℕ} {x : Label} (h : Tail 84 N x) :
    minor N x ∧ (short N x ∨ middle N x) ∨ marked N x ∨ field N x := by
  obtain ⟨p,hp,hn,hd⟩ := h
  have hs : square N x p := ⟨hp,hn,hd⟩
  by_cases ht : p ∣ (model x).c₄.natAbs
  · exact .inl ⟨⟨p,hp,hn,hd,.inr ht⟩,.inl ⟨p,hs,.inr ht⟩⟩
  by_cases he : p^50 ≤ N^9
  · left
    refine ⟨⟨p,hp,hn,hd,.inl he⟩,?_⟩
    rcases le_or_gt (p^12000) (N^1499) with h₁|h₁
    · exact .inl ⟨p,hs,.inl h₁⟩
    exact .inr ⟨p,hs,ht,h₁,he⟩
  rcases le_or_gt (p^24) (N^7) with h₁|h₁
  · exact .inr (.inl ⟨p,hs,ht,lt_of_not_ge he,h₁⟩)
  exact .inr (.inr ⟨p,hs,ht,h₁⟩)

theorem count_weight (x : Label) : weight x = 20 + 4*count x := by
  unfold weight count strict
  ring

theorem pointwise {N : ℕ} {x : Label} (hx : 0 ≤ count x) :
    tailWeight Selmer.order 84 N x ≤
      20 * (if minor N x then (1:ℝ) else 0) +
      4 * (if short N x then count x else 0) +
      4 * (if middle N x then count x else 0) +
      (if marked N x then weight x else 0) +
      (if field N x then weight x else 0) := by
  have hw : 0 ≤ weight x := by unfold weight; positivity
  have hm : (0:ℝ) ≤ if minor N x then 1 else 0 := by split <;> norm_num
  have hs : 0 ≤ if short N x then count x else 0 := by exact ite_nonneg hx le_rfl
  have hb : 0 ≤ if middle N x then count x else 0 := by exact ite_nonneg hx le_rfl
  have hd : 0 ≤ if marked N x then weight x else 0 := by exact ite_nonneg hw le_rfl
  have hf : 0 ≤ if field N x then weight x else 0 := by exact ite_nonneg hw le_rfl
  change (if Tail 84 N x then weight x else 0) ≤ _
  split
  next h =>
    rcases split_tail h with ⟨ho,hs'|hb'⟩|hd'|hf'
    · rw [ite_eq_left ho,ite_eq_left hs' ]
      linarith only [hb,hd,hf,count_weight x]
    · rw [ite_eq_left ho,ite_eq_left hb' ]
      linarith only [hs,hd,hf,count_weight x]
    · rw [ite_eq_left hd']
      linarith only [hm,hs,hb,hf]
    · rw [ite_eq_left hf']
      linarith only [hm,hs,hb,hd]
  · linarith only [hm,hs,hb,hd,hf]

theorem sum_bound {N : ℕ} {B : ℕ → Finset Label}
    (hu : B N ⊆ allLabels N)
    (hb : ∀ x ∈ B N, 0 ≤ count x) :
    ∑ x ∈ B N, tailWeight Selmer.order 84 N x ≤
      20 * (((allLabels N).filter (minor N)).card : ℝ) +
      4 * total B count short N + 4 * total B count middle N +
      total B weight marked N + total B weight field N := by
  refine le_trans (sum_le_sum (fun x h => pointwise (hb x h))) ?_
  conv_lhs => simp only [sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp only [total, sum_filter]
  have h := card_le_card (filter_subset_filter (minor N) hu)
  gcongr


theorem ordinary_limit
    (h : Tendsto (fun N =>
       (((allLabels N).filter (minor N)).card : ℝ) / (allLabels N).card) atTop (𝓝 0)) :
    Tendsto (fun N => (((allLabels N).filter (minor N)).card : ℝ) /
      (Nat.nthRoot 12 N : ℝ)^8) atTop (𝓝 0) := by
  have ht := h.mul Frequency.tendsto_volume
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [(tendsto_order.mp Frequency.tendsto_volume).1 0 (by norm_num)] with N hn
  have ht' : ((allLabels N).card : ℝ) ≠ 0 := by
    intro hz
    change 0 < ((allLabels N).card : ℝ) / _ at hn
    rw [hz,zero_div] at hn
    exact lt_irrefl _ hn
  change _ / ((allLabels N).card:ℝ) * (((allLabels N).card:ℝ) / _) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ ht']

variable {m : ℕ} [NeZero m] (u : Coverage.Quad m)

lemma normalized_size :
    Tendsto (fun N => ((unitFamily u N).card : ℝ) / (Nat.nthRoot 12 N : ℝ)^8)
      atTop (𝓝 (1 / (m:ℝ)^4 * 12)) := by
  have ht := (Frequency.tendsto_residue m u).mul Frequency.tendsto_volume
  apply ht.congr'
  filter_upwards [(tendsto_order.mp Frequency.tendsto_volume).1 0 (by norm_num)] with N hn
  have ht' : ((below Set.univ N).card : ℝ) ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hn
    exact lt_irrefl _ hn
  simp only [unitFamily, filter_cut, mem_singleton, ← mul_div_assoc, div_mul_cancel₀ _ ht']

structure Estimates : Prop where
  ordinary : Tendsto (fun N => (((allLabels N).filter (minor N)).card : ℝ) /
    (allLabels N).card) atTop (𝓝 0)
  flags : negligible (unitFamily u) count short
  projections : negligible (unitFamily u) count middle
  distinguished : negligible (unitFamily u) weight marked
  cubic : negligible (unitFamily u) weight field

theorem weighted (h : Estimates u) (hs : ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N, 0 ≤ count x) :
    Tendsto (largeMean (unitFamily u) Selmer.order 84) atTop (𝓝 0) := by
  have h₁ := (ordinary_limit h.ordinary).const_mul 20
  have h₂ := Tendsto.const_mul (4 : ℝ) h.flags
  have h₃ := Tendsto.const_mul (4 : ℝ) h.projections
  have ht := (((h₁.add h₂).add h₃).add h.distinguished).add h.cubic
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have ha := ht.div (normalized_size u) (by positivity)
  norm_num at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    apply div_nonneg _ (by positivity)
    exact sum_nonneg (fun x _ => by unfold tailWeight; split <;> positivity)
  · filter_upwards [hs, Frequency.root_atTop.eventually (eventually_gt_atTop 0)] with N hc hn
    have hu : unitFamily u N ⊆ allLabels N := by
      simp only [unitFamily,filter_cut]
      exact filter_subset .. 
    have hz : (Nat.nthRoot 12 N:ℝ)^8 ≠ 0 := by positivity
    simp only [Pi.div_apply, largeMean, avg, ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ hz]
    exact div_le_div_of_nonneg_right (sum_bound hu hc) (by positivity)

end TwoMarked.Moving

