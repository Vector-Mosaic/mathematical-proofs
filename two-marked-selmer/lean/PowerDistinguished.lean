import PowerSaving
import DistinguishedTail
import NodeWeight
import PackingPoints

/-! The weighted large nodal-prime range, with the numerical power saving
after paying for the dyadic intervals and the rounding of the height. -/
noncomputable section
namespace TwoMarked.Power
open Filter TwoMarked.Distinguished

theorem marked {m : ℕ} [NeZero m] {u : Coverage.Quad m} (hu : Exhaust.Witnessed u) :
    Saves (fun N => Moving.total (Exhaust.unitFamily u) Moving.weight Moving.marked N /
      (Nat.nthRoot 12 N:ℝ)^8) := by
  obtain ⟨K,hK,hw⟩ := Division.weight_bound ClassBound.pointwise_bound
    (show 0 < (0.0001:ℝ) by norm_num)
  have hlead := lead_pos
  have hlog := logCost_pos
  refine ⟨0.011,2^8 * 3 * logCost^8 * lead * K,by norm_num,by positivity,?_⟩
  have hb : Tendsto (fun N => scale (Flags.size N) lower) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [lower] : 0 < lower/2-1)).comp Flags.size_tends
  filter_upwards [hw m u hu,Flags.size_tends.eventually (eventually_gt_atTop 1),
    Flags.size_tends.eventually (eventually_ge_atTop (576*C)),
    hb.eventually (eventually_gt_atTop 288)] with N hwN hH hL hb'
  have he : Flags.size N = realHeight N := by rw [Flags.size,realHeight,one_div]
  rw [he] at hH hL hb' ⊢
  exact Window.at_height hu hK hwN (window_of_large hH hL) hb'

end TwoMarked.Power

#print axioms TwoMarked.Power.marked
