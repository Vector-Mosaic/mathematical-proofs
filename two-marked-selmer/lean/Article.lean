import Mean
import CorollaryPrimitive

/-!
# Theorems in the notation of the paper

The real parameter H is the twelfth root of the naive height. The
order in every average is the cardinality of the quotient of cocycles
in Selmer.lean, with local conditions at all finite places and at infinity.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked
open Coverage Corollary Exhaust

/-- Equivalence with the five ordinary inequalities on the first page. -/
theorem manuscript_box {H : ℝ} (h : 0 ≤ H) (R : Set Label) (a b r s : ℤ) :
    (a,b,r,s) ∈ labels R H ↔ (a,b,r,s) ∈ R ∧
      |(a:ℝ)| ≤ H ∧ |(b:ℝ)| ≤ H^3 ∧ |(r:ℝ)| ≤ H^2 ∧ |(s:ℝ)| ≤ H^2 ∧
      |-(r:ℝ)-s| ≤ H^2 ∧ (model (a,b,r,s)).Δ ≠ 0 := by
  have e (v : ℤ) (i j : ℕ) (hij : i*j = 12) :
      ((v.natAbs^j : ℕ) : ℝ) ≤ H^12 ↔ |(v:ℝ)| ≤ H^i := by
    have hj : j ≠ 0 := by rintro rfl; simp at hij
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, ← hij, pow_mul]
    exact pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hj
  rw [mem_labels,height]
  simp only [Nat.cast_max,max_le_iff,third, e _ 1 12 rfl,
    e _ 3 4 rfl,e _ 2 6 rfl,pow_one, Int.cast_sub,Int.cast_neg,and_assoc]

/-- The average with the paper's real parameter H. -/
def meanOn (R : Set Label) (H : ℝ) :=
  (∑ x ∈ labels R H, (Nat.card (Selmer.Sel₂ x) : ℝ)) / (labels R H).card

theorem mean_twelve : Tendsto (meanOn Set.univ) atTop (𝓝 12) :=
  exact_average.2.1.comp height_limit

theorem mean_residue {m : ℕ} [NeZero m] (U : Finset (Quad m)) (hU : U.Nonempty) :
    Tendsto (meanOn (cut U)) atTop (𝓝 12) :=
  (exact_average.2.2 m U hU).comp height_limit

/-- The contribution of all large prime squares tends to zero when
both cutoffs tend to infinity independently. -/
theorem jointly_small : Tight := by
  apply tight_of_bounds exact_average
  · intro m hm u hu
    obtain ⟨s⟩ := Mask.lower_inputs m u hu
    exact control_of_residue s.increasing s.sound s.size s.exceptions
  · obtain ⟨K,hK,h⟩ := Incidence.flag_supports
    intro m hm u hu
    have t := Mask.ranges_of_flags hu hK h
    exact ⟨Ordinary.tendsto_minor 84 le_rfl, t.flags, t.projections, t.distinguished, t.cubic⟩

theorem fixed_threshold_tail {Y : ℝ} (hY : 0 ≤ Y) :
    Tendsto (realTail Y) atTop (𝓝 (28 * (1 - realProduct Y))) :=
  fixed_real exact_average jointly_small hY

theorem large_family_mean (T : Tests) (h : T.Large) :
    0 < T.rate ∧
    Tendsto (fun H => ((labels T.family H).card : ℝ) / (labels Set.univ H).card)
      atTop (𝓝 T.rate) ∧
    Tendsto (meanOn T.family) atTop (𝓝 12) := by
  obtain ⟨_,hp⟩ := h.2
  exact ⟨T.rate_positive h,(restricted_frequency jointly_small T hp).comp height_limit,
    large_real exact_average jointly_small T h⟩

theorem primitive_average : Tendsto (meanOn primitive) atTop (𝓝 12) :=
  (primitive_mean exact_average jointly_small).comp height_limit

end TwoMarked

#print axioms TwoMarked.manuscript_box
#print axioms TwoMarked.mean_twelve
#print axioms TwoMarked.mean_residue
#print axioms TwoMarked.jointly_small
#print axioms TwoMarked.fixed_threshold_tail
#print axioms TwoMarked.large_family_mean
#print axioms TwoMarked.primitive_average
