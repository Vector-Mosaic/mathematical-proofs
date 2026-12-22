import Mathlib

/-! # Fixed residue limits for bounded archimedean weights

Tag every half-open cube of side h at a fixed relative offset.  This includes
the grids (m z + r)/R for any fixed vector of residues r modulo m.  Bounded
support and a.e. continuity suffice. No boundary-complexity estimate is used.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace TwoMarked.RealCount

variable {I : Type} [Fintype I] [DecidableEq I]

def tag (h : ℝ) (u : I → ℝ) (z : I → ℤ) : I → ℝ :=
  fun i => ((z i : ℝ) + u i) * h

def cell (h : ℝ) (z : I → ℤ) : Set (I → ℝ) :=
  Set.univ.pi (fun i => Set.Ico ((z i : ℝ) * h) (((z i : ℝ) + 1) * h))

def grid (I : Type) [Fintype I] [DecidableEq I] (A h : ℝ) : Finset (I → ℤ) :=
  Fintype.piFinset (fun _ : I => Icc ⌊-A / h - 1⌋ ⌈A / h⌉)

omit [DecidableEq I] in
theorem cell_measurable (h : ℝ) (z : I → ℤ) : MeasurableSet (cell h z) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

omit [DecidableEq I] in
theorem cell_volume (h : ℝ) (z : I → ℤ) :
    volume (cell h z) = ENNReal.ofReal h ^ Fintype.card I := by
  rw [cell, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico, add_mul]

omit [Fintype I] [DecidableEq I] in
theorem mem_cell {h : ℝ} (hh : 0 < h) (z : I → ℤ) (x : I → ℝ) :
    x ∈ cell h z ↔ (fun i => ⌊x i / h⌋) = z := by
  simp only [cell, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico,
    funext_iff, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]

theorem grid_support {A h : ℝ} (hh : 0 < h) {u : I → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (z : I → ℤ)
    (hs : ‖tag h u z‖ ≤ A) : z ∈ grid I A h := by
  rw [grid, Fintype.mem_piFinset]
  intro i
  have ht := abs_le.mp (show |tag h u z i| ≤ A from (norm_le_pi_norm _ _).trans hs)
  simp only [tag] at ht
  have h₁ := (le_div_iff₀ hh).mpr ht.2
  have h₂ := (div_le_iff₀ hh).mpr ht.1
  rw [mem_Icc]
  constructor
  · have := (Int.floor_le (-A/h-1)).trans (show -A/h-1 ≤ (z i : ℝ) by linarith [(hu i).2])
    exact_mod_cast this
  · have := (show (z i : ℝ) ≤ A/h by linarith [(hu i).1]).trans (Int.le_ceil _)
    exact_mod_cast this

omit [DecidableEq I] in
theorem tag_close {h : ℝ} (hh : 0 < h) {u : I → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (x : I → ℝ) :
    dist (tag h u (fun i => ⌊x i / h⌋)) x ≤ h := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hh.le]
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs, tag, abs_le]
  have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (x i / h))
  have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i / h))
  constructor <;> nlinarith [(hu i).1, (hu i).2]

def sample (f : (I → ℝ) → ℝ) (h : ℝ) (u x : I → ℝ) : ℝ :=
  f (tag h u (fun i => ⌊x i / h⌋))

variable {f : (I → ℝ) → ℝ} {u : I → ℝ} {A B h : ℝ}

theorem sample_eq_sum (hh : 0 < h) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ x, A < ‖x‖ → f x = 0) :
    sample f h u = fun x => ∑ z ∈ grid I A h,
      (cell h z).indicator (fun _ => f (tag h u z)) x := by
  funext x
  rw [sum_eq_single (fun i => ⌊x i / h⌋)]
  · rw [Set.indicator_of_mem ((mem_cell hh _ x).mpr rfl)]
    rfl
  · intro z _ hn
    exact Set.indicator_of_notMem (mt (mem_cell hh z x).mp (Ne.symm hn)) _
  · intro hn
    rw [Set.indicator_of_mem ((mem_cell hh _ x).mpr rfl)]
    exact hf _ (lt_of_not_ge (mt (grid_support hh hu _) hn))

omit [DecidableEq I] in
theorem cell_integrable (h : ℝ) (z : I → ℤ) (c : ℝ) :
    Integrable ((cell h z).indicator (fun _ => c)) volume := by
  rw [integrable_indicator_iff (cell_measurable _ _)]
  exact integrableOn_const (by rw [cell_volume]; finiteness)

theorem sample_integral (hh : 0 < h) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ x, A < ‖x‖ → f x = 0) :
    (∫ x, sample f h u x) = h ^ Fintype.card I * ∑' z, f (tag h u z) := by
  rw [sample_eq_sum hh hu hf, integral_finsetSum _ (fun z _ => cell_integrable _ z _),
    tsum_eq_sum (s := grid I A h) (fun z hz => hf _ (lt_of_not_ge (mt (grid_support hh hu z) hz))),
    mul_sum]
  refine sum_congr rfl ?_
  intro z _
  rw [integral_indicator (cell_measurable _ _), setIntegral_const, measureReal_def,
    cell_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, smul_eq_mul]



/-- The limit works for a.e. continuous weights with arbitrary exceptional sets of
volume zero, in particular for compact orbit cutoffs on the regular locus. -/
theorem tendsto_grid (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ x, A < ‖x‖ → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B)
    (hc : ∀ᵐ x ∂volume, ContinuousAt f x)
    (mesh : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < mesh n)
    (h0 : Tendsto mesh atTop (𝓝 0)) :
    Tendsto (fun n => mesh n ^ Fintype.card I * ∑' z, f (tag (mesh n) u z))
      atTop (𝓝 (∫ x, f x)) := by
  let D := Metric.closedBall (0 : I → ℝ) (A+1)
  have hD : MeasurableSet D := measurableSet_closedBall
  let bound := D.indicator (fun _ => B)
  have hi : Integrable bound volume := (integrable_indicator_iff hD).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (sample f (mesh n) u) volume := by
    filter_upwards [hp] with n hn
    rw [sample_eq_sum hn hu hf]
    exact (integrable_finsetSum _ (fun z _ => cell_integrable _ z _)).aestronglyMeasurable
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖sample f (mesh n) u x‖ ≤ bound x := by
    filter_upwards [hp, h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn h1
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ D
    · rw [show bound x = B by exact Set.indicator_of_mem hx _]
      exact hb _
    · have hx1 : A+1 < ‖x‖ := by
        simpa [D, Metric.mem_closedBall] using hx
      let y := tag (mesh n) u (fun i => ⌊x i / mesh n⌋)
      have hy : A < ‖y‖ := by
        have hd : dist x y ≤ mesh n := (dist_comm x y).trans_le (tag_close hn hu x)
        have he := dist_triangle x y 0
        rw [dist_zero_right, dist_zero_right] at he
        linarith
      rw [show bound x = 0 by exact Set.indicator_of_notMem hx _,
        show sample f (mesh n) u x = 0 from hf _ hy, norm_zero]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => sample f (mesh n) u x) atTop (𝓝 (f x)) := by
    filter_upwards [hc] with x hx
    apply hx.tendsto.comp (f := fun n => tag (mesh n) u (fun i => ⌊x i / mesh n⌋))
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hp] with n hn using tag_close hn hu x
  apply (tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hi hlim).congr'
  filter_upwards [hp] with n hn using sample_integral hn hu hf

/-- Each fixed residue class has its exact fraction of the real mass. -/
theorem tendsto_coset (hf : ∀ x, A < ‖x‖ → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B)
    (hc : ∀ᵐ x ∂volume, ContinuousAt f x)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (m : ℕ) [NeZero m] (r : I → ZMod m) :
    Tendsto (fun n => (∑' z : I → ℤ, f (fun i => ((m : ℝ) * z i + (r i).val) / R n))
      / R n ^ Fintype.card I) atTop (𝓝 ((∫ x, f x) / (m : ℝ) ^ Fintype.card I)) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let off : I → ℝ := fun i => (r i).val / (m : ℝ)
  have hu : ∀ i, off i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr ?_⟩
    exact_mod_cast (ZMod.val_lt (r i)).le
  have hn := hR.eventually (eventually_gt_atTop 0)
  have hg := tendsto_grid hu hf hb hc (fun n => (m : ℝ) / R n)
    (hn.mono fun _ h => div_pos hp h) (tendsto_const_nhds.div_atTop hR)
  apply (hg.div_const ((m : ℝ) ^ Fintype.card I)).congr'
  filter_upwards [hn] with n h
  have he : ∀ z : I → ℤ, tag ((m:ℝ) / R n) off z =
      (fun i => ((m:ℝ) * z i + (r i).val) / R n) := by
    intro z
    ext i
    simp only [tag, off]
    field_simp
  simp only [he, div_pow]
  field_simp

end TwoMarked.RealCount

