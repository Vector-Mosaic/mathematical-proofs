import PowerRealStatement

/-!
# Passing the power saving to real heights

The average of a nonnegative weight on a finite union is bounded by
the sum of its averages on the pieces, even if some are empty. This
avoids a division by an asymptotic class frequency. Rounding H¹² down
can only add primes to the event, and changes the height scale by at
most a factor of two.
-/

noncomputable section
open Filter Finset
open scoped Classical
namespace TwoMarked.Power

private theorem saves_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Saves (f i)) : Saves (fun N => ∑ i ∈ s, f i N) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,1,one_pos,one_pos,Eventually.of_forall ?_⟩
    intro N
    simp only [sum_empty]
    unfold Flags.size
    positivity
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem union_bound {m : ℕ} (U : Finset (Coverage.Quad m)) (N : ℕ)
    (f : Label → ℝ) (hf : ∀ x, 0 ≤ f x) :
    avg (below (Exhaust.cut U) N) f ≤ ∑ i ∈ U, avg (Exhaust.unitFamily i N) f := by
  have he : ∑ x ∈ below (Exhaust.cut U) N, f x =
      ∑ i ∈ U, ∑ x ∈ Exhaust.unitFamily i N, f x := by
    simp only [Exhaust.unitFamily,Exhaust.filter_cut,mem_singleton,sum_filter]
    rw [Finset.sum_comm]
    simp [sum_ite_eq]
  rw [avg, he, sum_div]
  refine sum_le_sum fun i hi => ?_
  by_cases h : (Exhaust.unitFamily i N).Nonempty
  · have hs : Exhaust.unitFamily i N ⊆ below (Exhaust.cut U) N := by
      simp only [Exhaust.unitFamily,Exhaust.filter_cut,mem_singleton]
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h₁, h₂.symm ▸ hi⟩
    exact div_le_div_of_nonneg_left (sum_nonneg fun x _ => hf x)
      (Nat.cast_pos.mpr (card_pos.mpr h)) (Nat.cast_le.mpr (card_le_card hs))
  · simp [avg,not_nonempty_iff_eq_empty.mp h]

private def atScale (b : ℝ) (N : ℕ) (x : Label) : ℝ :=
  if Corollary.Beyond ⌊Flags.size N ^ b⌋₊ x then Moving.weight x else 0

private theorem witnessed_union (hw : WitnessSaving) {m : ℕ} [NeZero m]
    (U : Finset (Coverage.Quad m)) (hU : ∀ u ∈ U, Exhaust.Witnessed u)
    {b : ℝ} (hb : 0 < b) :
    Saves (fun N => avg (below (Exhaust.cut U) N) (atScale b N)) := by
  have hs := saves_sum U (fun i N => avg (Exhaust.unitFamily i N) (atScale b N))
    (fun i hi => hw m i (hU i hi) b hb)
  apply hs.mono
  exact Eventually.of_forall fun N => union_bound U N _
    (fun x => ite_nonneg (Corollary.weight_nonneg x) le_rfl)

private theorem rounded_scale {H : ℝ} (hH : 1 ≤ H) :
    H / 2 ≤ Flags.size ⌊H^12⌋₊ ∧ Flags.size ⌊H^12⌋₊ ≤ H := by
  have hpos : 0 ≤ H := zero_le_one.trans hH
  have hr : 0 ≤ Flags.size ⌊H^12⌋₊ := by unfold Flags.size; positivity
  have h : Flags.size ⌊H^12⌋₊ ^ 12 = (⌊H^12⌋₊:ℝ) := by
    rw [Flags.size, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  constructor
  · have hn : 1 ≤ (⌊H^12⌋₊:ℝ) := by
      exact_mod_cast (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hH)
    apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ (0:ℕ)) hr
    rw [div_pow,h]
    linarith only [hn,Nat.lt_floor_add_one (H^12)]
  · apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ (0:ℕ)) hpos
    rw [h]
    exact Nat.floor_le (by positivity)

private theorem rounded_weight {N : ℕ} {β H : ℝ} (hβ : 0 < β)
    (hH : Flags.size N ≤ H) (x : Label) :
    (if ∃ p : ℕ, p.Prime ∧ H^β < p ∧ p^2 ∣ (model x).Δ.natAbs
       then 16 + (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) ≤ atScale β N x := by
  have hn : 0 ≤ Flags.size N := by unfold Flags.size; positivity
  unfold atScale
  split
  · rename_i h
    obtain ⟨p,hp,hp',hd⟩ := h
    have he : Corollary.Beyond ⌊Flags.size N ^ β⌋₊ x :=
      ⟨p,hp,(Nat.floor_lt (by positivity)).mpr
        ((Real.rpow_le_rpow hn hH hβ.le).trans_lt hp'),hd⟩
    rw [ite_eq_left he]
    exact le_rfl
  · exact ite_nonneg (Corollary.weight_nonneg x) le_rfl

theorem real_bound (hw : WitnessSaving) : WeightedTail := by
  intro m _ U _ hU β hβ
  obtain ⟨c,C,hc,hC,h⟩ := witnessed_union hw U hU hβ
  refine ⟨c,C / (2:ℝ)^(-c),hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),Corollary.height_limit.eventually h] with H hH hN
  obtain ⟨hlo,hhi⟩ := rounded_scale hH
  refine le_trans (b := avg (below (Exhaust.cut U) ⌊H^12⌋₊) (atScale β ⌊H^12⌋₊)) ?_
    (hN.trans ?_)
  · exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => rounded_weight hβ hhi x)
      (by positivity)
  · have hpos := zero_lt_one.trans_le hH
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (neg_nonpos.mpr hc.le)
    refine (mul_le_mul_of_nonneg_left hr hC.le).trans_eq ?_
    rw [Real.div_rpow hpos.le (by positivity)]
    ring

end TwoMarked.Power
#print axioms TwoMarked.Power.real_bound
