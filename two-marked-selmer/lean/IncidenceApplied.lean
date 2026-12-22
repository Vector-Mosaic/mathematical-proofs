import IncidenceShifted
import TransferenceApplied

/-! # Applying the curve and surface incidence bounds to the moving sieve -/

noncomputable section
namespace TwoMarked.Moving
open TwoMarked.Orbit TwoMarked.Flags TwoMarked.Exhaust TwoMarked.Incidence
open TwoMarked.Incidence.Chart
open Filter Topology Finset
open scoped Classical

/-- Only the single-flag box remains to bound the full flag contribution. -/
theorem flagSupports_of_single {K : ℝ}
    (h : ∀ᶠ T : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ T ≤ p ∧ (p : ℝ) < 2*T) →
      let r := T^((1:ℝ)/3+1/35976)
      ∃ s : Cover P r (1/35976) K 13, captured s (fun p => singleBox r p (balancedFlags p))) :
    ∃ A : ℝ, 559872 ≤ A ∧ FlagSupports A := by
  obtain ⟨C,hC,hc⟩ := shifted_cover
  obtain ⟨D,hD,hd⟩ := from_residual
  let L := max 559872 (max K C)
  have hL : 559872 ≤ L := le_max_left _ _
  have hK : K ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : C ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D + L,by linarith,?_⟩
  unfold FlagSupports
  filter_upwards [eventually_ge_atTop (1048576:ℝ),h] with T hT ht
  intro P hp
  let r := T^((1:ℝ)/3+1/35976)
  have hr : 0 < r := by
    have hT' : 0 < T := by linarith
    unfold r
    positivity
  have hP (p) (hm : p ∈ P) : p.Prime ∧ T ≤ p :=
    ⟨(hp _ hm).1,(hp _ hm).2.1⟩
  obtain ⟨s,hs⟩ := ht P hp
  obtain ⟨g,hg⟩ := hc T L P balancedFlags hT hC' hP
  have he : (s.E.card:ℝ) ≤ L * r^13 * r^((1:ℝ)/35976) := s.exact_bound.trans (by gcongr)
  have hf : (∑ p ∈ P, ((s.F p).card:ℝ)) ≤ L * r^(13+3) := s.mod_bound.trans (by gcongr)
  apply hd T L P balancedFlags hT (by linarith) hP _ ⟨s.E,s.F,he,hf⟩ g hs hg
  intro p hm x hx
  let : Fact p.Prime := ⟨(hp _ hm).1⟩
  exact mem_balancedFlags.mp hx

end TwoMarked.Moving
end

#print axioms TwoMarked.Moving.flagSupports_of_single
