import Article
import SelmerCanonical

/-!
# The mean with the usual Kummer-image definition inside continuous H¹

The sum is indexed by the smooth labels themselves. For each label the
proof of nonsingularity is supplied by membership, so every summand can
be written using the all-place Selmer subgroup without a default case.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked
open Coverage Exhaust Corollary

def kummerMean (R : Set Label) (H : ℝ) : ℝ :=
  (∑ x ∈ (labels R H).attach,
    (Nat.card (Selmer.canonicalSelmer (mem_labels.mp x.property).2.2) : ℝ)) /
      (labels R H).card

theorem kummerMean_eq (R : Set Label) : kummerMean R = meanOn R := by
  funext H
  unfold kummerMean meanOn
  congr 1
  rw [← Finset.sum_attach (labels R H) (fun x => (Nat.card (Selmer.Sel₂ x) : ℝ))]
  exact Finset.sum_congr rfl (fun x _ =>
    congrArg Nat.cast (Selmer.order_eq_canonical_card (mem_labels.mp x.property).2.2).symm)

/-- The main theorem, stated using a subgroup of H¹(ℚ,E[2]). -/
theorem kummer_average :
    (∀ (x : Label) (h : (model x).Δ ≠ 0), Finite (Selmer.canonicalSelmer h)) ∧
    Tendsto (kummerMean Set.univ) atTop (𝓝 12) ∧
    ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
      Tendsto (kummerMean (cut U)) atTop (𝓝 12) := by
  refine ⟨fun _ h => Selmer.finite_canonicalSelmer h, ?_, ?_⟩
  · rw [kummerMean_eq]
    exact mean_twelve
  · intro m hm U hu
    rw [kummerMean_eq]
    exact mean_residue U hu

end TwoMarked

#print axioms TwoMarked.kummer_average
