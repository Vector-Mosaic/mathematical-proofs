import Article

/-!
# Selmer elements above a prime threshold

The auxiliary weight 16 + #Sel₂ in the sieve simultaneously controls
equations and elements. Here we remove it from the final formulas. The
complementary family with squarefree discriminant has positive density,
even when we impose the test at 2 and 3.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked
open Coverage Exhaust Corollary

/-- The power saving for the number of Selmer elements itself. -/
theorem selmer_power :
    ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    (∀ u ∈ U, Witnessed u) →
    ∀ β : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      (∑ x ∈ labels (cut U) H,
        if ∃ p : ℕ, p.Prime ∧ H^β < p ∧ p^2 ∣ (model x).Δ.natAbs
        then (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) /
        (labels (cut U) H).card ≤ C * H^(-c) := by
  intro m hm U hU hu β hb
  obtain ⟨c,C,hc,hC,h⟩ := weighted_prime_tail m U hU hu β hb
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h] with H hH
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)) hH
  split <;> simp

def selmerTail (Y H : ℝ) :=
  (∑ x ∈ labels Set.univ H,
    if ∃ p : ℕ, p.Prime ∧ Y < p ∧ p^2 ∣ (model x).Δ.natAbs
    then (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) / (labels Set.univ H).card

theorem selmer_tail {Y : ℝ} (hy : 0 ≤ Y) :
    Tendsto (selmerTail Y) atTop (𝓝 (12 * (1 - realProduct Y))) := by
  have hp : (squareFree ⌊Y⌋₊).Permits ⌊Y⌋₊ :=
    fun _ hpr _ x hx => (squareFree_allows _ hpr x).mpr (fun _ => hx)
  have hn := (restricted_size exact_average jointly_small _ hp).comp height_limit
  rw [real_product_eq hy,product_eq,mul_sub,mul_one]
  refine (mean_twelve.sub hn).congr' (Eventually.of_forall fun H => ?_)
  simp only [Function.comp_apply,meanOn,labels,contribution,selmerTail,allLabels]
  rw [sum_restricted (squareFree ⌊Y⌋₊).family,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [squareFree_family]
  simp only [Beyond,Nat.floor_lt hy,size,Selmer.order]
  split_ifs <;> simp

theorem selmer_tail_bound :
    Asymptotics.IsBigO atTop (fun Y : ℝ => 12 * (1 - realProduct Y))
      (fun Y : ℝ => 1 / (Y * Real.log Y)) := by
  convert real_logarithm.const_mul_left (3/7:ℝ) using 1
  funext y
  ring

/-- The curve y² + y = x³ - x has discriminant 37. -/
theorem squarefree_example :
    (model (0,1,-1,0)).Δ = 37 := by decide

theorem squarefree_large : (squareFree 0).Large := by
  constructor
  · intro p hp
    have hn : (squareFree 0).allows p (0,1,-1,0) := by
      rw [squareFree_allows _ hp]
      intro _
      rw [Ordinary.Square,squarefree_example]
      change ¬ p^2 ∣ (37 : ℕ)
      rw [pow_two]
      have hs : Squarefree (37 : ℕ) := (by norm_num : Nat.Prime 37).squarefree
      exact fun h => hp.ne_one (Nat.isUnit_iff.mp (hs p h))
    have hc : 0 < ((squareFree 0).accepted p).card := card_pos.mpr ⟨_,hn⟩
    have := hp.pos
    unfold density
    positivity
  · exact ⟨0,fun _ hp _ x hx => (squareFree_allows _ hp x).mpr (fun _ => hx)⟩

def squarefreeLabels : Set Label :=
  {x | ∀ p : ℕ, p.Prime → ¬ p^2 ∣ (model x).Δ.natAbs}

theorem squarefree_average :
    0 < realProduct 0 ∧
    Tendsto (fun H => ((labels squarefreeLabels H).card : ℝ) / (labels Set.univ H).card)
      atTop (𝓝 (realProduct 0)) ∧
    Tendsto (meanOn squarefreeLabels) atTop (𝓝 12) := by
  have he : squarefreeLabels = (squareFree 0).family := by
    ext x
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    simpa only [hp.pos,true_implies,Ordinary.Square] using (squareFree_allows 0 hp x).symm
  rw [he,real_product_eq le_rfl,Nat.floor_zero,product_eq]
  exact large_family_mean _ squarefree_large

end TwoMarked

#print axioms TwoMarked.selmer_tail
#print axioms TwoMarked.selmer_tail_bound
#print axioms TwoMarked.squarefree_average

#print axioms TwoMarked.selmer_power
