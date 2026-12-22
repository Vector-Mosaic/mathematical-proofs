import Mathlib

/-! # Haar measure of p-adic residue balls

The unit ball is a union of exactly pⁿ translates of the ball of
radius p⁻ⁿ. The ambient measure on the field may have any normalization.
-/

open MeasureTheory Metric Topology Set
open scoped ENNReal Pointwise
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume
variable {p : ℕ} [Fact p.Prime]

def unit (p : ℕ) [Fact p.Prime] : TopologicalSpace.PositiveCompacts ℚ_[p] :=
  ⟨⟨closedBall 0 1,isCompact_closedBall _ _⟩,by
    rw [(IsUltrametricDist.isOpen_closedBall _ one_ne_zero).interior_eq]
    exact ⟨0,mem_closedBall_self zero_le_one⟩⟩

def radius (p n : ℕ) : ℝ := (p : ℝ)^(-(n : ℤ))

theorem radius_le (n : ℕ) : radius p n ≤ 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [radius,zpow_neg,zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hp)

theorem congruent (n : ℕ) (x y : ℤ_[p]) :
    dist (x : ℚ_[p]) y ≤ radius p n ↔ PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [dist_eq_norm,← PadicInt.coe_sub,PadicInt.norm_coe,radius,
    PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero]

def cell (p n : ℕ) [Fact p.Prime] (a : ZMod (p ^ n)) :=
  closedBall (a.val : ℚ_[p]) (radius p n)

theorem mem_cell (n : ℕ) (a : ZMod (p ^ n)) (x : ℤ_[p]) :
    (x : ℚ_[p]) ∈ cell p n a ↔ PadicInt.toZModPow n x = a := by
  rw [cell,Metric.mem_closedBall,← PadicInt.coe_natCast,congruent,map_natCast,
    ZMod.natCast_zmod_val]

theorem cells_union (n : ℕ) :
    ⋃ a : ZMod (p ^ n), cell p n a = closedBall 0 1 := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨a,ha⟩
    have hy : (a.val : ℚ_[p]) ∈ closedBall 0 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,← PadicInt.coe_natCast,PadicInt.norm_coe]
      exact PadicInt.norm_le_one _
    rw [IsUltrametricDist.closedBall_eq_of_mem hy]
    exact closedBall_subset_closedBall (radius_le n) ha
  · intro h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact ⟨_, (mem_cell n _ (⟨x,h⟩ : ℤ_[p])).mpr rfl⟩

theorem cells_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (cell p n)) := by
  intro a b h
  refine Set.disjoint_left.mpr (fun {x} hx hy => h ?_)
  have hu : x ∈ closedBall 0 1 :=
    (cells_union (p := p) n) ▸ Set.mem_iUnion.mpr ⟨a,hx⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  exact ((mem_cell n a (⟨x,hu⟩ : ℤ_[p])).mp hx).symm.trans
    ((mem_cell n b (⟨x,hu⟩ : ℤ_[p])).mp hy)

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

theorem translated (a : ℚ_[p]) (r : ℝ) :
    μ (closedBall a r) = μ (closedBall 0 r) := by
  simpa only [Metric.vadd_closedBall,vadd_eq_add,add_zero] using
    measure_vadd μ a (closedBall (0 : ℚ_[p]) r)

theorem volume (a : ℚ_[p]) (n : ℕ) :
    μ (closedBall a (radius p n)) = ENNReal.ofReal (radius p n) * μ (closedBall 0 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : μ (closedBall 0 1) = ((p : ℝ≥0∞)^n) * μ (closedBall 0 (radius p n)) := by
    rw [← cells_union n,measure_iUnion (cells_disjoint n) (fun _ => measurableSet_closedBall),
      tsum_fintype]
    simp only [cell,translated μ,Finset.sum_const,Finset.card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_pow]
  rw [translated μ a, h, ← mul_assoc]
  have h' : (p : ℝ≥0∞)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [show ENNReal.ofReal (radius p n) = ((p : ℝ≥0∞)^n)⁻¹ by
    rw [radius,zpow_neg,zpow_natCast,ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow hp.le, ENNReal.ofReal_natCast],
    ENNReal.inv_mul_cancel h' (by finiteness),one_mul]

end TwoMarked.Jacobian.PadicVolume
