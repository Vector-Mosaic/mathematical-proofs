import MSetup
import ITSeries

/-!
# Interpolation from an analytic germ on a strip

The first step treats the parameter dependence of Taylor coefficients.
Uniform bounds in the disk make difference quotients converge uniformly
on the closed strip. Separate regularity therefore suffices, including on
the two boundary lines.
-/

noncomputable section
namespace PrimeTwists.Moment

open Complex Filter Metric Set
open scoped Topology

section Coefficients

variable {r M : ℝ} {t : ℂ}

/-- A bound for one analytic divided difference throughout a closed disk. -/
private theorem norm_dslope_le {f : ℂ → ℂ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall t r))
    (hM : ∀ y ∈ closedBall t r, ‖f y‖ ≤ M) :
    ∀ y ∈ closedBall t r, ‖dslope f t y‖ ≤ (M + M) / r := by
  have hcl := closure_ball t hr.ne'
  have hd : DiffContOnCl ℂ (dslope f t) (ball t r) :=
    ((hf.dslope t).differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  intro y hy
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ (hcl.symm ▸ hy)
  intro w hw
  have hw' := frontier_ball_subset_sphere hw
  have hdw := mem_sphere.mp hw'
  have hne : w ≠ t := dist_pos.mp (hdw.trans_gt hr)
  rw [dslope_of_ne _ hne, slope_def_field, norm_div, ← dist_eq_norm w t, hdw]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (hM w (sphere_subset_closedBall hw')) (hM t (mem_closedBall_self hr.le)))) hr.le

/-- The error of the first divided difference is bounded by the distance
to the centre times a uniform bound on the second divided difference. -/
private theorem tendsto_dslope {F : ℂ → ℂ → ℂ} {S : Set ℂ} (hr : 0 < r)
    (hf : ∀ z ∈ S, AnalyticOnNhd ℂ (F z) (closedBall t r))
    (hM : ∀ z ∈ S, ∀ y ∈ closedBall t r, ‖F z y‖ ≤ M) :
    TendstoUniformlyOn (fun y z => dslope (F z) t y)
      (fun z => deriv (F z) t) (𝓝[≠] t) S := by
  let D := (M + M) / r
  let B := (D + D) / r
  have ha : Tendsto (fun y => dist y t * B) (𝓝[≠] t) (𝓝 0) := by
    have hc : Continuous (fun y => dist y t * B) := by fun_prop
    simpa using (hc.continuousWithinAt (x := t) (s := {t}ᶜ)).tendsto
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ha.eventually_lt_const hε,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds t hr)] with y hεy hy z hz
  have hd : ∀ x ∈ closedBall t r, ‖dslope (F z) t x‖ ≤ D :=
    norm_dslope_le hr (hf z hz) (hM z hz)
  have hb : ‖dslope (dslope (F z) t) t y‖ ≤ B :=
    norm_dslope_le hr ((hf z hz).dslope t) hd y hy
  rw [dist_comm, dist_eq_norm, ← dslope_same, ← sub_smul_dslope, norm_smul, ← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb dist_nonneg) hεy

/-- In a separately holomorphic bounded family, every Taylor coefficient
is holomorphic in the open parameter set and continuous up to the prescribed
boundary. No compactness of the parameter set is needed. -/
theorem regular_iteratedDeriv {F : ℂ → ℂ → ℂ} {U S V : Set ℂ}
    (ho : IsOpen U) (hs : U ⊆ S) (hv : IsOpen V)
    (hz : ∀ y ∈ V, DifferentiableOn ℂ (fun z => F z y) U)
    (hc : ∀ y ∈ V, ContinuousOn (fun z => F z y) S)
    (ht : ∀ z ∈ S, AnalyticOnNhd ℂ (F z) V)
    (hb : ∀ z ∈ S, ∀ y ∈ V, ‖F z y‖ ≤ M) (n : ℕ) :
    ∀ t ∈ V, DifferentiableOn ℂ (fun z => iteratedDeriv n (F z) t) U ∧
      ContinuousOn (fun z => iteratedDeriv n (F z) t) S := by
  induction n with
  | zero => exact fun t ht => by simpa only [iteratedDeriv_zero] using And.intro (hz t ht) (hc t ht)
  | succ n ih =>
    intro t ht'
    obtain ⟨ρ,hρ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds ht')
    have hr := half_pos hρ
    have hin : closedBall t (ρ/2) ⊆ V :=
      (closedBall_subset_closedBall (half_le_self hρ.le)).trans hsub
    let G := fun z => iteratedDeriv n (F z)
    have hg : ∀ z ∈ S, AnalyticOnNhd ℂ (G z) (closedBall t (ρ/2)) := by
      intro z hz'
      rw [show G z = deriv^[n] (F z) from iteratedDeriv_eq_iterate]
      exact ((ht z hz').iterated_deriv n).mono hin
    have hbound : ∀ z ∈ S, ∀ y ∈ closedBall t (ρ/2),
        ‖G z y‖ ≤ n.factorial * M / (ρ/2)^n := by
      intro z hz' y hy
      have hinc : closedBall y (ρ/2) ⊆ V := by
        refine (closedBall_subset_closedBall' ?_).trans hsub
        linarith [mem_closedBall.mp hy]
      apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
        ((ht z hz').differentiableOn.mono
          (closure_ball_subset_closedBall.trans hinc)).diffContOnCl
      exact fun u hu => hb z hz' u (hinc (sphere_subset_closedBall hu))
    have hlim := tendsto_dslope hr hg hbound
    have hreg : ∀ᶠ y in 𝓝[≠] t,
        DifferentiableOn ℂ (fun z => dslope (G z) t y) U ∧
        ContinuousOn (fun z => dslope (G z) t y) S := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds ht')]
        with y hy hy'
      have hyne : y ≠ t := hy
      simp_rw [dslope_of_ne _ hyne, slope_def_field]
      exact ⟨((ih y hy').1.sub (ih t ht').1).div_const _,
        ((ih y hy').2.sub (ih t ht').2).div_const _⟩
    simp_rw [iteratedDeriv_succ]
    exact ⟨(hlim.mono hs).tendstoLocallyUniformlyOn.differentiableOn
      (hreg.mono fun _ hx => hx.1) ho, hlim.continuousOn (hreg.mono fun _ hx => hx.2).frequently⟩

end Coefficients

/-- Cauchy's bound for the ordinary power-series coefficient. -/
private theorem taylor_norm {f : ℂ → ℂ} {t : ℂ} {r C : ℝ} (n : ℕ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall t r))
    (hC : ∀ y ∈ closedBall t r, ‖f y‖ ≤ C) :
    ‖iteratedDeriv n f t / (n.factorial : ℂ)‖ ≤ C * (r⁻¹) ^ n := by
  have hd := (hf.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hm := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun y hy => hC y (sphere_subset_closedBall hy))
  rw [norm_div, norm_natCast]
  refine (div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ n.factorial)).trans_eq ?_
  have hn : (0 : ℝ) < n.factorial := by positivity
  rw [inv_pow]
  field_simp

/-- The closed Cauchy disk fits strictly inside both cuts defining the
continuation window. This includes its leftmost point. -/
theorem cauchyDisk_subset_windowT :
    closedBall (100 : ℂ) (100 + 1/16) ⊆ windowT := by
  intro t ht
  have hb := mem_closedBall.mp ht
  rw [dist_eq_norm] at hb
  have hlo := (abs_le.mp ((abs_re_le_norm _).trans hb)).1
  have hhi := norm_sub_norm_le t (100 : ℂ)
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- An extension at the right edge and the sign under reflection suffice
to give extensions of the same size on both edges. -/
private theorem extend_edges (F : ℂ → ℂ → ℂ) (ε : ℤˣ) {C : ℝ}
    (he : ∀ z : ℂ, z.re = -12 → ∀ t ∈ ball (100 : ℂ) 1,
      F z t = ((ε : ℤ) : ℂ) * F (-z) t)
    (hw : ∀ z : ℂ, z.re = 12 → ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L windowT ∧
      (∀ t ∈ windowT, ‖L t‖ ≤ C) ∧ F z =ᶠ[𝓝 100] L)
    (z : ℂ) (hz : |z.re| = 12) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L windowT ∧ (∀ t ∈ windowT, ‖L t‖ ≤ C) ∧
      F z =ᶠ[𝓝 100] L := by
  rcases le_total 0 z.re with hp | hn
  · exact hw z ((abs_of_nonneg hp).symm.trans hz)
  rw [abs_of_nonpos hn] at hz
  obtain ⟨L,hL,hb,ha⟩ := hw (-z) (by rw [neg_re, hz])
  refine ⟨fun t => ((ε : ℤ) : ℂ) * L t, analyticOnNhd_const.mul hL, ?_, ?_⟩
  · intro t ht
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using hb t ht
  · filter_upwards [ha, ball_mem_nhds (100 : ℂ) (by norm_num : (0 : ℝ) < 1)] with t ht ht'
    exact (he z (by linarith) t ht').trans (congrArg (((ε : ℤ) : ℂ) * ·) ht)

/-- Continue the expansion at 100 across the larger disk by controlling
its coefficients at the two edges, then throughout the strip. -/
theorem interpolate (F : ℂ → ℂ → ℂ) (ε : ℤˣ)
    (hz : ∀ t ∈ ball (100 : ℂ) 1, DifferentiableOn ℂ (fun z => F z t) {z | |z.re| < 12})
    (hc : ∀ t ∈ ball (100 : ℂ) 1, ContinuousOn (fun z => F z t) {z | |z.re| ≤ 12})
    (ht : ∀ z : ℂ, |z.re| ≤ 12 → AnalyticOnNhd ℂ (F z) (ball (100 : ℂ) 1))
    (hb : ∃ M : ℝ, ∀ z : ℂ, |z.re| ≤ 12 → ∀ t ∈ ball (100 : ℂ) 1, ‖F z t‖ ≤ M)
    (he : ∀ z : ℂ, z.re = -12 → ∀ t ∈ ball (100 : ℂ) 1,
      F z t = ((ε : ℤ) : ℂ) * F (-z) t)
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = 12 → ∃ L : ℂ → ℂ,
      AnalyticOnNhd ℂ L windowT ∧ (∀ t ∈ windowT, ‖L t‖ ≤ C) ∧ F z =ᶠ[𝓝 100] L) :
    ∃ b C, StripSeries b 12 (100 + 1/16) C ∧
      ∀ z : ℂ, |z.re| ≤ 12 → ∀ t ∈ ball (100 : ℂ) 1, F z t = diskSum b 100 z t := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨C,_,hC⟩ := hw
  let b := fun (n : ℕ) (z : ℂ) => iteratedDeriv n (F z) 100 / (n.factorial : ℂ)
  have hs : {z : ℂ | |z.re| < 12} ⊆ {z : ℂ | |z.re| ≤ 12} :=
    fun z hy => (show |z.re| < 12 from hy).le
  have hreg (n : ℕ) := regular_iteratedDeriv (isOpen_strip 12) hs
    isOpen_ball hz hc ht hM n 100 (mem_ball_self (by norm_num))
  refine ⟨b,C,⟨by norm_num, by norm_num, fun n => (hreg n).1.div_const _,
    fun n => (hreg n).2.div_const _, ?_, ?_⟩, ?_⟩
  · intro n
    have hi : closedBall (100 : ℂ) (1/2) ⊆ ball (100 : ℂ) 1 :=
      closedBall_subset_ball (by norm_num)
    exact ⟨M * (((1/2 : ℝ)⁻¹) ^ n), fun z hz' =>
      taylor_norm n (by norm_num) ((ht z hz').mono hi) (fun t hy => hM z hz' t (hi hy))⟩
  · intro n z hz'
    obtain ⟨L,hL,hbL,hg⟩ := extend_edges F ε he hC z hz'
    dsimp [b]
    rw [hg.iteratedDeriv_eq n]
    exact taylor_norm n (by norm_num) (hL.mono cauchyDisk_subset_windowT)
      (fun t hy => hbL t (cauchyDisk_subset_windowT hy))
  · intro z hz' t ht'
    unfold diskSum
    apply Eq.symm
    apply HasSum.tsum_eq
    convert hasSum_taylorSeries_on_ball (ht z hz').differentiableOn ht' using 1
    funext n
    dsimp [b]
    rw [div_eq_mul_inv]
    ring

#print axioms regular_iteratedDeriv
#print axioms cauchyDisk_subset_windowT
#print axioms interpolate

end PrimeTwists.Moment
