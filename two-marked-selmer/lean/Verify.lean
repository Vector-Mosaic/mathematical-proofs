import Article
import CheckMain
import SelmerEmbedding
import KummerMean
import Solution
import SelmerTail

/-!
# Statements checked for the paper

CheckMain spells out the three clauses of ExactAverage separately. Here
the input is the real side parameter, so that the cutoff on naive height
is H¹². No variable in this file stands for a sieve, counting theorem,
local density computation, finiteness theorem or external arithmetic result.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked
open Coverage Corollary Exhaust

/-- The average, the weighted tail and both corollaries, with their own
quantifiers. This conjunction also serves as a single proof-export root. -/
theorem article_results :
    ExactAverage ∧ Power.WeightedTail ∧
    Tendsto (meanOn Set.univ) atTop (𝓝 12) ∧
    (∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
      Tendsto (meanOn (cut U)) atTop (𝓝 12)) ∧
    (∀ Y : ℝ, 0 ≤ Y → Tendsto (realTail Y) atTop (𝓝 (28 * (1 - realProduct Y)))) ∧
    Asymptotics.IsBigO atTop (fun Y : ℝ => 28 * (1 - realProduct Y))
      (fun Y : ℝ => 1 / (Y * Real.log Y)) ∧
    (∀ T : Tests, T.Large →
      0 < T.rate ∧
      Tendsto (fun H => ((labels T.family H).card : ℝ) / (labels Set.univ H).card)
        atTop (𝓝 T.rate) ∧
      Tendsto (meanOn T.family) atTop (𝓝 12)) ∧
    Tendsto (meanOn primitive) atTop (𝓝 12) :=
  ⟨exact_average, weighted_prime_tail, mean_twelve, fun _ _ U => mean_residue U,
    fun _ => fixed_threshold_tail, real_logarithm, large_family_mean, primitive_average⟩

/-- Formulas for the number of Selmer elements, with no additive weight. -/
theorem selmer_results :
    (∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
      (∀ u ∈ U, Witnessed u) →
      ∀ β : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
        (∑ x ∈ labels (cut U) H,
          if ∃ p : ℕ, p.Prime ∧ H^β < p ∧ p^2 ∣ (model x).Δ.natAbs
          then (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) /
          (labels (cut U) H).card ≤ C * H^(-c)) ∧
    (∀ Y : ℝ, 0 ≤ Y → Tendsto (selmerTail Y) atTop (𝓝 (12 * (1 - realProduct Y)))) ∧
    Asymptotics.IsBigO atTop (fun Y : ℝ => 12 * (1 - realProduct Y))
      (fun Y : ℝ => 1 / (Y * Real.log Y)) ∧
    0 < realProduct 0 ∧
    Tendsto (fun H => ((labels squarefreeLabels H).card : ℝ) / (labels Set.univ H).card)
      atTop (𝓝 (realProduct 0)) ∧
    Tendsto (meanOn squarefreeLabels) atTop (𝓝 12) :=
  ⟨selmer_power,fun _ => selmer_tail,selmer_tail_bound,squarefree_average⟩

end TwoMarked

open TwoMarked TwoMarked.Coverage TwoMarked.Corollary

#audit_theorem TwoMarked.article_results :
  ExactAverage ∧
  (∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    (∀ u ∈ U, Exhaust.Witnessed u) →
    ∀ β : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      (∑ x ∈ labels (Exhaust.cut U) H,
        if ∃ p : ℕ, p.Prime ∧ H^β < p ∧ p^2 ∣ (model x).Δ.natAbs
        then 16 + (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) /
        (labels (Exhaust.cut U) H).card ≤ C * H^(-c)) ∧
  Tendsto (fun H =>
      (∑ x ∈ labels Set.univ H, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
        (labels Set.univ H).card) atTop (𝓝 12) ∧
  (∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    Tendsto (fun H =>
      (∑ x ∈ labels (Exhaust.cut U) H, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
        (labels (Exhaust.cut U) H).card) atTop (𝓝 12)) ∧
  (∀ Y : ℝ, 0 ≤ Y → Tendsto (realTail Y) atTop (𝓝 (28 * (1 - realProduct Y)))) ∧
  Asymptotics.IsBigO atTop (fun Y : ℝ => 28 * (1 - realProduct Y))
    (fun Y : ℝ => 1 / (Y * Real.log Y)) ∧
  (∀ T : Tests, T.Large →
    0 < T.rate ∧
    Tendsto (fun H => ((labels T.family H).card : ℝ) / (labels Set.univ H).card)
      atTop (𝓝 T.rate) ∧
    Tendsto (meanOn T.family) atTop (𝓝 12)) ∧
  Tendsto (meanOn primitive) atTop (𝓝 12)

#print axioms TwoMarked.article_results
#print axioms TwoMarked.exact_average
#print axioms TwoMarked.weighted_prime_tail
#print axioms TwoMarked.manuscript_box
#print axioms TwoMarked.Selmer.everywhere_iff_kummer_images
#print axioms TwoMarked.Selmer.everywhere_iff_all_embeddings

#audit_theorem TwoMarked.kummer_average :
  (∀ (x : Label) (h : (model x).Δ ≠ 0), Finite (Selmer.canonicalSelmer h)) ∧
  Tendsto (fun H =>
    (∑ x ∈ (labels Set.univ H).attach,
      (Nat.card (Selmer.canonicalSelmer (mem_labels.mp x.property).2.2) : ℝ)) /
        (labels Set.univ H).card) atTop (𝓝 12) ∧
  ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    Tendsto (fun H =>
      (∑ x ∈ (labels (Exhaust.cut U) H).attach,
        (Nat.card (Selmer.canonicalSelmer (mem_labels.mp x.property).2.2) : ℝ)) /
          (labels (Exhaust.cut U) H).card) atTop (𝓝 12)

#print axioms TwoMarked.kummer_average
#print axioms TwoMarked.Selmer.canonicalEquiv
#print axioms TwoMarked.Selmer.mem_canonicalSelmer

#audit_theorem TwoMarked.selmer_results :
  (∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    (∀ u ∈ U, Exhaust.Witnessed u) →
    ∀ β : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      (∑ x ∈ labels (Exhaust.cut U) H,
        if ∃ p : ℕ, p.Prime ∧ H^β < p ∧ p^2 ∣ (model x).Δ.natAbs
        then (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) /
        (labels (Exhaust.cut U) H).card ≤ C * H^(-c)) ∧
  (∀ Y : ℝ, 0 ≤ Y → Tendsto (fun H =>
    (∑ A ∈ labels Set.univ H,
      if ∃ p : ℕ, p.Prime ∧ Y < p ∧ p^2 ∣ (model A).Δ.natAbs
      then (Nat.card (Selmer.Sel₂ A) : ℝ) else 0) /
        (labels Set.univ H).card) atTop (𝓝 (12 * (1 - realProduct Y)))) ∧
  Asymptotics.IsBigO atTop (fun Y : ℝ => 12 * (1 - realProduct Y))
    (fun Y : ℝ => 1 / (Y * Real.log Y)) ∧
  0 < realProduct 0 ∧
  Tendsto (fun H => ((labels {x | ∀ p : ℕ, p.Prime → ¬ p^2 ∣ (model x).Δ.natAbs} H).card : ℝ)
    / (labels Set.univ H).card) atTop (𝓝 (realProduct 0)) ∧
  Tendsto (meanOn {x | ∀ p : ℕ, p.Prime → ¬ p^2 ∣ (model x).Δ.natAbs}) atTop (𝓝 12)

#audit_theorem MarkedMean.solution : MarkedMean.Conclusion

#print axioms TwoMarked.selmer_results
#print axioms MarkedMean.solution
