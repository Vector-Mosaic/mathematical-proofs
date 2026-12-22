import PowerSaving
import SieveRemainder
import Exhaust

/-! # A uniform power bound for all discarded shapes

The sieve cutoff may vary with the height. Squaring the fourth power
of the dyadic logarithm leaves an eighth power, eventually bounded by
the scale itself. This saves a quarter power of the label height in
the cusp. The other two terms use the geometric sieve and the tail
in the product of the four shape parameters. -/

noncomputable section
namespace TwoMarked.Power
open Flags Mask Filter Topology Finset
open scoped Classical

private theorem dyadic_eighth :
    ∀ᶠ C : ℝ in atTop, ((Nat.log 2 ⌊C⌋₊ : ℝ) + 1)^8 ≤ C := by
  let k := fun C : ℝ => Nat.log 2 ⌊C⌋₊
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (2^n : ℕ))]
      with C hC
    exact Nat.le_log_of_pow_le (by decide) hC
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1:ℝ) < 2 by norm_num)).comp
    ((tendsto_add_atTop_nat 1).comp hk)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with C hC hh
  change (↑(k C + 1) : ℝ)^8 / 2^(k C + 1) < 1/2 at hh
  rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) (k C),div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_lt_mul_iff_of_pos_right (by norm_num : (0:ℝ)<2)] at hh
  apply hh.le.trans
  have h : 0 < ⌊C⌋₊ := Nat.floor_pos.mpr hC
  exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 h.ne') (Nat.floor_le (by linarith))

variable {q : ℕ} {P : ℕ → ℕ} {τ K : ℝ} {F : ℕ → Finset Label}

private theorem save_cusp (s : ∀ N, Shapes q (P N) (F N) (orbitScale K N)) (hk : 1 ≤ K) :
    Saves (fun N => ((s N).cusp.card:ℝ) / Flags.size N ^ 8) := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨1/4,16 * (3^16 * 16^15) * K^16, by norm_num, by positivity, ?_⟩
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),
    (scale_tends hk).eventually dyadic_eighth] with N hn hg
  let C := orbitScale K N
  let l := (Nat.log 2 ⌊C⌋₊ : ℝ) + 1
  have h : 0 < Flags.size N := zero_lt_one.trans_le hn
  have hc : 0 < C := by unfold C; rw [scale_eq K hn]; positivity
  have hw : (Flags.size N ^ ((1:ℝ)/4)) ^ 2 ≤ C := by
    rw [← Real.rpow_mul_natCast h.le, show (1:ℝ)/4*↑(2:ℕ) = 1/2 by norm_num]
    unfold C
    rw [scale_eq K hn]
    exact le_mul_of_one_le_left (by positivity) hk
  have hb : l^4 * Flags.size N ^ ((1:ℝ)/4) ≤ C := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) hc.le
    rw [mul_pow,←pow_mul,show 4*2=8 by decide,sq C]
    exact mul_le_mul hg hw (by positivity) hc.le
  apply (div_le_div_of_nonneg_right (s N).cusp_bound (by positivity : 0 ≤ Flags.size N^8)).trans
  rw [RealCount.cuspCost, Real.rpow_neg h.le]
  change 16 * (l^4 * (3^16*(16*C)^15)) / Flags.size N^8 ≤ _
  rw [div_le_iff₀ (by positivity),←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = 16 * (3^16 * 16^15) * C^15 * (l^4 * Flags.size N ^ ((1:ℝ)/4)) := by ring
    _ ≤ 16 * (3^16 * 16^15) * C^15 * C := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [mul_assoc,←pow_succ,show C^16 = _ from scale_power K hn]
      simp only [mul_assoc]

private theorem save_deep (s : ∀ N, Shapes q (P N) (F N) (orbitScale K N))
    (hk : 1 ≤ K) (hτ : 0 < τ) :
    Saves (fun N => (((s N).deep τ N).card:ℝ) / Flags.size N ^ 8) := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨τ,3^16 * 16^16 * K^16 * 16,hτ,by positivity,?_⟩
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop 0]
    with N hn hN
  have hh := zero_lt_one.trans_le hn
  apply (div_le_div_of_nonneg_right ((s N).deep_bound τ hN)
    (by positivity : 0 ≤ Flags.size N ^ 8)).trans_eq
  rw [mul_pow,scale_power K hn,Real.rpow_neg hh.le]
  field_simp

private theorem save_bad (s : ∀ N, Shapes q (P N) (F N) (orbitScale K N))
    (hk : 1 ≤ K) (hτ : 0 ≤ τ) (hu : τ ≤ 0.000001) :
    Saves (fun N => (((s N).bad τ N).card:ℝ)/Flags.size N^8) := by
  obtain ⟨A,hA,hg⟩ := GeometricSieve.exceptional_sieve
  have hp := zero_lt_one.trans_le hk
  have h₁ : Saves (fun N => 2*K^16 * Flags.size N^(-(1/7-64*τ))) :=
    ⟨1/7-64*τ,2*K^16,by linarith,by positivity,Eventually.of_forall fun _ => le_rfl⟩
  have h₂ : Saves (fun N => K^15 * Flags.size N^(-(1/2-60*τ))) :=
    ⟨1/2-60*τ,K^15,by linarith,by positivity,Eventually.of_forall fun _ => le_rfl⟩
  apply ((h₁.add h₂).const_mul hA).mono
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ))] with N hn
  have hw : 1 ≤ Moving.radius K τ N :=
    one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow hn (by linarith))
  have hb := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/7)
  have hs := hg _ _ (Nat.floor_pos.mpr hw) (Nat.floor_pos.mpr hb)
    (((s N).bad τ N).image (s N).B) ((s N).bad_image hn hτ)
  have hin : Set.InjOn (s N).B ((s N).bad τ N) :=
    (s N).injective.mono (filter_subset _ _)
  rw [card_image_of_injOn hin] at hs
  have hl := hs.trans (mul_le_mul_of_nonneg_left (Shapes.floors hb hw) hA.le)
  apply (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ Flags.size N^8)).trans_eq
  rw [mul_div_assoc,Shapes.bad_power K τ hn]

private theorem discard_volume (s : ∀ N, Shapes q (P N) (F N) (orbitScale K N))
    (hk : 1 ≤ K) (hd : 0 < τ) (hu : τ ≤ 0.000001) :
    Saves (fun N => (((s N).discard τ N).card:ℝ)/Flags.size N^8) := by
  apply (((save_cusp s hk).add (save_deep s hk hd)).add (save_bad s hk hd.le hu)).mono
  refine Eventually.of_forall fun N => ?_
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (s N).discard_bound τ N) (by positivity)

theorem discard {m q : ℕ} (u : Coverage.Quad m) {P : ℕ → ℕ} {τ K : ℝ}
    (s : ∀ N, Mask.Shapes q (P N) (Exhaust.unitFamily u N) (Mask.orbitScale K N))
    (hk : 1 ≤ K) (hd : 0 < τ) (hu : τ ≤ 0.000001) :
    Saves (fun N => (((s N).discard τ N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8) := by
  apply ((discard_volume s hk hd hu).const_mul (by positivity : 0 < (2:ℝ)^8)).mono
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ)),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1)] with N hn hN
  have hp := zero_lt_one.trans_le hn
  rw [mul_comm ((2:ℝ)^8),div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (size_le N hN) _) (by positivity)

#print axioms discard

end TwoMarked.Power
