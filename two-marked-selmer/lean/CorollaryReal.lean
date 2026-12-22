import Corollary

/-! # The two corollaries with the manuscript's real parameters H and Y -/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary

def labels (R : Set Label) (H : ℝ) := below R ⌊H^12⌋₊

theorem mem_labels {R : Set Label} {H : ℝ} {x : Label} :
    x ∈ labels R H ↔ x ∈ R ∧ (height x:ℝ) ≤ H^12 ∧ (model x).Δ ≠ 0 := by
  rw [labels,mem_below,Nat.le_floor_iff (by positivity : 0 ≤ H^12)]

theorem height_limit : Tendsto (fun H : ℝ => ⌊H^12⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop (by decide : 12 ≠ 0))

def realProduct (Y : ℝ) :=
  ∏' p : ℕ, if p.Prime ∧ Y < p then 1 - rho p else 1

theorem real_product_eq {Y : ℝ} (hY : 0 ≤ Y) : realProduct Y = product ⌊Y⌋₊ := by
  simp only [realProduct,product,Nat.floor_lt hY]

def realTail (Y H : ℝ) :=
  (∑ x ∈ labels Set.univ H,
    if ∃ p : ℕ, p.Prime ∧ Y < p ∧ p^2 ∣ (model x).Δ.natAbs
    then 16 + (Nat.card (Selmer.Sel₂ x):ℝ) else 0) / (labels Set.univ H).card

theorem fixed_real (h : ExactAverage) (ht : Tight) {Y : ℝ} (hY : 0 ≤ Y) :
    Tendsto (realTail Y) atTop (𝓝 (28 * (1 - realProduct Y))) := by
  rw [real_product_eq hY]
  refine ((fixed_threshold h ht ⌊Y⌋₊).comp height_limit).congr' (Eventually.of_forall fun H => ?_)
  simp only [Function.comp_apply,tail,avg,Beyond,Nat.floor_lt hY,realTail,labels,
    Moving.weight,Selmer.order,Exhaust.allLabels]

theorem real_logarithm :
    Asymptotics.IsBigO atTop (fun Y : ℝ => 28 * (1 - realProduct Y))
      (fun Y : ℝ => 1 / (Y * Real.log Y)) := by
  refine Asymptotics.IsBigO.of_bound (120960 * Real.log 4) ?_
  filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
  have hy : 0 < Y := by linarith
  have hn : 3 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hy.le).mpr (by norm_num; exact hY)
  let n := (⌊Y⌋₊:ℝ)
  have hn' : 3 ≤ n := by unfold n; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hupper : Y ≤ 2*n := by unfold n at *; linarith [Nat.lt_floor_add_one Y]
  have hylog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hnlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog : Real.log Y ≤ 2 * Real.log n := by
    calc
      _ ≤ Real.log (2*n) := Real.log_le_log hy hupper
      _ = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn0.ne'
      _ ≤ Real.log n + Real.log n :=
        add_le_add_left (Real.log_le_log (by norm_num) (by linarith)) _
      _ = _ := (two_mul _).symm
  have hden : Y * Real.log Y ≤ 4 * (n * Real.log n) := by
    calc
      _ ≤ 2*n*(2*Real.log n) := mul_le_mul hupper hlog hylog.le (by positivity)
      _ = _ := by ring
  obtain ⟨ha,hb⟩ := threshold_bound hn
  rw [real_product_eq hy.le,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg (by positivity),mul_one_div]
  refine hb.trans ((div_le_div_iff₀ (mul_pos hn0 hnlog) (mul_pos hy hylog)).mpr ?_)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans (le_of_eq (by ring))

theorem large_real (h : ExactAverage) (ht : Tight) (T : Tests) (hT : T.Large) :
    Tendsto (fun H => (∑ x ∈ labels T.family H, (Nat.card (Selmer.Sel₂ x):ℝ)) /
      (labels T.family H).card) atTop (𝓝 12) :=
  (large_mean h ht T hT).comp height_limit

end TwoMarked.Corollary
