import PowerSmallBound
import PowerOrdinary
import PowerDiscard

/-! # Power saving for the weighted short-prime tail

The threshold is Y = ⌊H^b⌋ for any fixed b > 0. The mask cutoff max 17 Y
eventually equals Y. The discrepancy saves H^(-1/14) since
N^(3/84 - 1/24) = H^(-1/14), where H = N^(1/12).
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.Power
open Coverage Exhaust Comparison Mask

theorem small {m : ℕ} [NeZero m] {u : Quad m} (hu : Witnessed u) (b : ℝ) (hb : 0 < b) :
    Saves (fun N => avg (unitFamily u N) (Corollary.shortWeight (⌊Flags.size N ^ b⌋₊,N))) := by
  let Y := fun N => ⌊Flags.size N ^ b⌋₊
  let P := fun N => max 17 (Y N)
  have hP (N) : 17 ≤ P N := le_max_left _ _
  have ht : Tendsto Y atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp Flags.size_tends)
  obtain ⟨q,hq⟩ := small_point hu
  let A := fun j N => shapes q (P j) N (cut {u})
  obtain ⟨L,hL,hr⟩ := small_residue u A one_constant
    (fun N => lt_of_lt_of_le (by decide) (hP N)) 0.000001
  have hd := (discard u (P := P) (fun N => A N N) one_constant
    (by norm_num : 0 < (0.000001:ℝ)) le_rfl).unit u
  have hc := ((cutoff_inv b hb).add small_discrepancy).const_mul hL
  have ha := (small_labels u b hb).const_mul (by norm_num : (0:ℝ) < 20)
  apply (ha.add ((hd.add hc).const_mul (by norm_num : (0:ℝ) < 4))).mono
  filter_upwards [ht.eventually (eventually_ge_atTop 17),hr] with N hY hN
  have he : P N = Y N := max_eq_right hY
  refine (hq P N (Y N) (hP N) he.le).trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [congrArg (fun n : ℕ => (n:ℝ)) he] at hN
  exact hN

end TwoMarked.Power

#print axioms TwoMarked.Power.small
