import IncidenceMultipleCount
import IncidenceDegenerateBridge
import IncidenceAccidental
import IncidenceBorder
import IncidenceSingle
import IncidenceApplied
import IncidenceGramSelect
import IncidenceGramCount

/-! # The single-flag estimate

Outside the multiple and degenerate loci the unique flag, if any,
is too small to be balanced. Only boundedly many reductions can
give another flag.
-/

noncomputable section
namespace TwoMarked.Incidence
open Geometric Finset Transference Flags Chart Orbit Filter
open scoped Classical

def exceptional (r : ℝ) : Finset Tensor :=
  ((cube 16 ⌊r⌋₊).filter Multiple) ∪
    ((cube 16 ⌊r⌋₊).filter (· ∈ degenerateSet Gram.Kbar))

theorem exceptional_small :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ((exceptional r).card : ℝ) ≤ C * r^13 * r^((1:ℝ)/35976) := by
  obtain ⟨M,hm,hc⟩ := multiple_count (Gram.rank_two_count Gram.nice_count)
  obtain ⟨D,hd⟩ := degenerate_count Gram.Kbar
  refine ⟨M+D*2^13, by positivity, ?_⟩
  intro r hr
  unfold exceptional
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add,add_mul,add_mul]
  refine add_le_add (hc _ hr) ?_
  refine (Nat.cast_le.mpr (hd ⌊r⌋₊)).trans ?_
  push_cast
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by norm_num)))
  rw [mul_assoc,← mul_pow]
  gcongr
  linarith [Nat.floor_le (show 0 ≤ r by linarith)]

theorem not_exceptional {r : ℝ} (hr : 1 ≤ r) {B : Tensor}
    (hb : B ∈ cube 16 ⌊r⌋₊) (he : B ∉ exceptional r) :
    ∃ v : Inputs, (∀ i, v i ≠ 0) ∧ flagHeight v ≤ 120*(32*r)^5 ∧
      Geometric.Unique B (fun i j => (v i j : Gram.Kbar)) := by
  by_cases hs : ∃ v : Frame Gram.Kbar, Singular B v
  · obtain ⟨v,hv⟩ := hs
    have hu : Geometric.Unique B v := by
      intro w hw
      by_contra hn
      exact he (mem_union_left _ (mem_filter.mpr ⟨hb,v,w,hv,hw,hn⟩))
    apply small_primitive B (zero_le_one.trans hr) hb hv hu
    exact fun _ _ hs ha hL =>
      he (mem_union_right _ (mem_filter.mpr ⟨hb,degenerate_of_unique hv hu hs ha hL⟩))
  · exact Accidental.of_empty hr hs

theorem flag_supports : ∃ K : ℝ, 559872 ≤ K ∧ Moving.FlagSupports K := by
  obtain ⟨C,hc,he⟩ := exceptional_small
  obtain ⟨D,hd⟩ := accidental_bound
  let K := max C ((D:ℝ)*3^16)
  apply Moving.flagSupports_of_single (K := K)
  filter_upwards [hd,eventually_ge_atTop (1:ℝ)] with T hT ht
  intro P hp r
  have hr : 1 ≤ r := Real.one_le_rpow ht (by norm_num)
  apply single_cover (E := exceptional r) (D := D) hr (fun p h => (hp p h).1) _
    (le_max_right _ _)
  · intro B hb h
    obtain ⟨v,hv,hh,hu⟩ := not_exceptional hr hb h
    exact hT P (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) B hb v hv hh hu
  · have : C ≤ K := le_max_left _ _
    exact (he r hr).trans (by gcongr)

end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.flag_supports
