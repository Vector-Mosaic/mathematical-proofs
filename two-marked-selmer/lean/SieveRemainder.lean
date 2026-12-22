import SieveRemainderBad

/-! The total number discarded from an integral orbit group is negligible
on the full height scale, with no asymptotic assumptions on the labels. -/
open Filter Topology Finset TwoMarked.Flags
open scoped Classical
noncomputable section
namespace TwoMarked.Mask

set_option maxHeartbeats 900000
variable {q P N : ℕ} {F : ℕ → Finset Label} {τ K : ℝ}

lemma scale_tends (hk : 1 ≤ K) : Tendsto (orbitScale K) atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp size_tends
  refine (h.const_mul_atTop (zero_lt_one.trans_le hk)).congr' ?_
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ))] with N hn
  exact (scale_eq K hn).symm

lemma scale_power (K : ℝ) (hN : 1 ≤ Flags.size N) :
    orbitScale K N ^ 16 = K^16 * (Flags.size N)^8 := by
  rw [scale_eq K hN,mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hN)]
  norm_num

namespace Shapes

theorem cusp_small (s : ∀ N, Shapes q P (F N) (orbitScale K N)) (hk : 1 ≤ K) :
    Tendsto (fun N => ((s N).cusp.card:ℝ)/(Flags.size N)^8) atTop (𝓝 0) := by
  have h := (RealCount.tendsto_cusp.comp (scale_tends hk)).mul_const (K^16)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ))] with N hn
  have hp := zero_lt_one.trans_le hk
  apply (div_le_div_of_nonneg_right (s N).cusp_bound (by positivity : 0 ≤ (Flags.size N)^8)).trans_eq
  change _ = RealCount.cuspCost (orbitScale K N) / orbitScale K N ^ 16 * K^16
  rw [scale_power K hn]
  field_simp

theorem deep_small (s : ∀ N, Shapes q P (F N) (orbitScale K N)) (hτ : 0 < τ) :
    Tendsto (fun N => (((s N).deep τ N).card:ℝ)/(Flags.size N)^8) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop hτ).comp size_tends).const_mul
    (3^16 * 16^16 * K^16 * 16)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop 0]
    with N hn hN
  have hp := zero_lt_one.trans_le hn
  apply (div_le_div_of_nonneg_right ((s N).deep_bound τ hN) (by positivity : 0 ≤ (Flags.size N)^8)).trans_eq
  change _ = _ * Flags.size N^(-τ)
  rw [mul_pow,scale_power K hn,Real.rpow_neg hp.le]
  field_simp

theorem discard_volume (s : ∀ N, Shapes q P (F N) (orbitScale K N)) (hk : 1 ≤ K)
    (hτ : 0 < τ) (hu : τ ≤ 0.000001) :
    Tendsto (fun N => (((s N).discard τ N).card:ℝ)/(Flags.size N)^8) atTop (𝓝 0) := by
  have h := ((cusp_small s hk).add (deep_small s hτ)).add (bad_small s hk hτ.le hu)
  simp only [zero_add] at h
  refine squeeze_zero (fun _ => by positivity) (fun N => ?_) h
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (s N).discard_bound τ N) (by positivity)

theorem discard_small (s : ∀ N, Shapes q P (F N) (orbitScale K N)) (hk : 1 ≤ K)
    (hτ : 0 < τ) (hu : τ ≤ 0.000001) :
    Tendsto (fun N => (((s N).discard τ N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8) atTop (𝓝 0) := by
  have h := (discard_volume s hk hτ hu).mul_const ((2:ℝ)^8)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1)] with N hn hN
  have hp := zero_lt_one.trans_le hn
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (size_le N hN) _) (by positivity)

end Shapes
end TwoMarked.Mask

#print axioms TwoMarked.Mask.Shapes.discard_small
