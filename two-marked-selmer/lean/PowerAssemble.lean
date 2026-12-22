import PowerSaving
import Ranges
import CorollaryShort
import ArithmeticCells

/-!
# Adding the four power savings with the original Selmer weights

A union bound on nonnegative masses suffices. We restore the
denominator of the witnessed cylinder only once, after the estimates
have been added on the common scale.
-/

noncomputable section
namespace TwoMarked.Power
open Filter Topology Finset Exhaust Comparison
open scoped Classical

variable {m : ℕ} [NeZero m] {u : Coverage.Quad m}

def bounded (u : Coverage.Quad m) (w : Label → ℝ) (L : ℕ → Label → Prop) :=
  Saves (fun N => Moving.total (unitFamily u) w L N / (Nat.nthRoot 12 N:ℝ)^8)

theorem relatives {w : ℕ → Label → ℝ}
    (hn : ∀ N x, 0 ≤ w N x)
    (h : Saves (fun N => (∑ x ∈ unitFamily u N, w N x) / (Nat.nthRoot 12 N:ℝ)^8)) :
    Saves (fun N => avg (unitFamily u N) (w N)) := by
  let d : ℝ := 1 / (m:ℝ)^4 * 12
  have hpm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hd : 0 < d := by unfold d; positivity
  apply (h.const_mul (by positivity : 0 < 2/d)).mono
  filter_upwards [(tendsto_order.mp (Moving.normalized_size u)).1 (d/2) (half_lt_self hd)]
    with N hN
  let t := (Nat.nthRoot 12 N:ℝ)^8
  let f := ((unitFamily u N).card:ℝ)
  change d/2 < f/t at hN
  have ht : 0 < t := by
    by_contra! he
    have h0 : t = 0 := le_antisymm he (by unfold t; positivity)
    rw [h0,div_zero] at hN
    linarith
  have hft := (lt_div_iff₀ ht).mp hN
  have hf : 0 < f := lt_trans (by positivity) hft
  let n := ∑ x ∈ unitFamily u N, w N x
  have hnn : 0 ≤ n := sum_nonneg fun x _ => hn N x
  change n / f ≤ 2 / d * (n / t)
  rw [div_mul_div_comm,div_le_div_iff₀ hf (by positivity),mul_assoc (2:ℝ),mul_left_comm]
  nlinarith [mul_le_mul_of_nonneg_left (show d*t ≤ 2*f by linarith) hnn]

theorem combine (hu : Witnessed u)
    (ho : Saves (fun N => (((allLabels N).filter (Moving.minor N)).card:ℝ) /
      (Nat.nthRoot 12 N:ℝ)^8))
    (hf : bounded u Moving.count Moving.short)
    (hp : bounded u Moving.count Moving.middle)
    (hd : bounded u Moving.weight Moving.marked)
    (hc : bounded u Moving.weight Moving.field) :
    Saves (largeMean (unitFamily u) Selmer.order 84) := by
  apply relatives (w := fun N => tailWeight Selmer.order 84 N)
    (by intros; unfold tailWeight; split <;> positivity)
  unfold bounded at hf hp hd hc
  apply (((((ho.const_mul (by norm_num : (0:ℝ) < 20)).add
    (hf.const_mul (by norm_num : (0:ℝ) < 4))).add
      (hp.const_mul (by norm_num : (0:ℝ) < 4))).add hd).add hc).mono
  filter_upwards with N
  simp only [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (Moving.sum_bound (B := unitFamily u)
    (by rw [unitFamily,filter_cut]; exact filter_subset ..)
    (Exhaust.nonnegative hu N)) (by positivity)

omit [NeZero m] in
theorem combine_small {b : ℝ}
    (h : Saves (largeMean (unitFamily u) Selmer.order 84))
    (hs : Saves (fun N => avg (unitFamily u N)
      (Corollary.shortWeight (⌊Flags.size N ^ b⌋₊, N)))) :
    Saves (fun N => avg (unitFamily u N)
      (fun x => if Corollary.Beyond ⌊Flags.size N ^ b⌋₊ x then Moving.weight x else 0)) := by
  apply (hs.add h).mono
  filter_upwards with N
  rw [largeMean,avg,avg,avg,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  let Y := ⌊Flags.size N ^ b⌋₊
  have hn : 0 ≤ Moving.weight x := by unfold Moving.weight; positivity
  change (if Corollary.Beyond Y x then Moving.weight x else 0) ≤
    (if Window.Small Y 84 N x then Moving.weight x else 0) +
      (if Tail 84 N x then Moving.weight x else 0)
  split
  next hab =>
    obtain ⟨p,hp,hy,hp2⟩ := hab
    rcases le_or_gt (p^84) N with h1|h1
    · rw [ite_eq_left (show Window.Small Y 84 N x from ⟨p,hp,hy,h1,hp2⟩)]
      exact le_add_of_nonneg_right (ite_nonneg hn le_rfl)
    · rw [ite_eq_left (show Tail 84 N x from ⟨p,hp,h1,hp2⟩)]
      exact le_add_of_nonneg_left (ite_nonneg hn le_rfl)
  exact add_nonneg (ite_nonneg hn le_rfl) (ite_nonneg hn le_rfl)

end TwoMarked.Power
