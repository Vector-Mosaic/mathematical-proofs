import ITInterpolate
import NLNear
import MPDiagonal
import MWFactors

/-!
# Agreement with the regularized series at the diagonal

Fix the strip parameter z and continue in t from the germ at 100.
On the large disk the near condition is exactly a real half-plane cut.
The resulting convex intersection contains both the centre and z
whenever z is in the disk.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter Metric Set
open scoped Classical Topology

/-- On the near side the zeta factor is evaluated strictly in the
half-plane of absolute convergence throughout the entire window. -/
theorem analytic_secondFactor (E : ShortCurve) (M : ℕ) [NeZero M] {z : ℂ}
    (hz : 10 < z.re) : AnalyticOnNhd ℂ (secondFactor E M z) windowT := by
  intro t ht
  let w := fun u : ℂ => 2 + 2*u + 2*z
  have hw : 1 < (w t).re := by
    norm_num [w]
    linarith [ht.1]
  have hf : AnalyticAt ℂ w t :=
    (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add analyticAt_const
  have ha := (analytic_zetaAway M hw).comp (f := w) hf
  have hl : AnalyticAt ℂ (fun u : ℂ => u + z) t := analyticAt_id.fun_add analyticAt_const
  exact (((hl.fun_mul (analyticAt_const (v := Complex.exp (z ^ 2)))).fun_mul
    (analyticAt_const (v := arch E z))).fun_mul
      (analyticAt_const (v := omitEuler E M (-z)))).fun_mul ha

private theorem near_of_ball {z t : ℂ} (ht : t ∈ ball (100 : ℂ) (100 + 1/16))
    (hre : z.re - 3 < t.re) : t ∈ nearT z := by
  refine ⟨cauchyDisk_subset_windowT (ball_subset_closedBall ht), ?_⟩
  rw [sub_re, add_re, one_re]
  linarith

theorem ball_subset_nearT {z : ℂ} (hz' : z.re ≤ 12) :
    ball (100 : ℂ) 1 ⊆ nearT z := by
  intro t ht
  have h := mem_ball.mp ht
  rw [dist_eq_norm] at h
  have hl := (abs_lt.mp ((abs_re_le_norm _).trans_lt h)).1
  norm_num at hl
  exact near_of_ball (ball_subset_ball (by norm_num) ht) (by linarith)

/-- After multiplication by the common factor the finite character sum
is analytic on the entire near region. -/
theorem analytic_secondSide_near (E : ShortCurve) (M : ℕ) [NeZero M] {z : ℂ}
    (hz : 10 < z.re) (hz' : z.re ≤ 12) :
    AnalyticOnNhd ℂ (secondSide E M z) (nearT z) := by
  obtain ⟨_,_,h⟩ := innerN_near E M
  have hs : AnalyticOnNhd ℂ (secondFactor E M z) (nearT z) :=
    fun t ht => analytic_secondFactor E M hz t ht.1
  apply hs.mul
  exact Finset.analyticOnNhd_fun_sum (f := fun (ψ : DirichletCharacter ℂ M) t =>
    (if ψ ^ 2 = 1 then (1:ℂ) else 0) * innerN E M ψ z t)
    _ (fun ψ _ => analyticOnNhd_const.mul (h ψ z hz hz').1)

/-- Continue in t across the part of the interpolated disk where the
original regularized expression is holomorphic. -/
theorem agree_near (E : ShortCurve) (M : ℕ) [NeZero M]
    {b : ℕ → ℂ → ℂ} {C : ℝ} (hs : StripSeries b 12 (100+1/16) C)
    {z : ℂ} (hz : 10 < z.re) (hz' : z.re ≤ 12)
    (ha : ∀ t ∈ ball (100 : ℂ) 1, diskSum b 100 z t = secondSide E M z t)
    {t : ℂ} (ht : dist t (100 : ℂ) < (100 + 1/16 : ℝ)) (ht' : z.re - 3 < t.re) :
    diskSum b 100 z t = secondSide E M z t := by
  let U := ball (100 : ℂ) (100 + 1/16) ∩ {u : ℂ | z.re - 3 < u.re}
  have hu : Convex ℝ U := (convex_ball ..).inter (convex_halfSpace_re_gt _)
  have h₀ : (100 : ℂ) ∈ U :=
    ⟨mem_ball_self (by norm_num), by change z.re - 3 < (100 : ℂ).re; norm_num; linarith⟩
  have hd : AnalyticOnNhd ℂ (diskSum b 100 z) U := by
    have hstrip : |z.re| ≤ 12 := (abs_of_pos (by linarith : 0 < z.re)).trans_le hz'
    intro u h
    apply (hs.diff_right 100 hstrip).analyticOnNhd isOpen_ball u
    simpa only [ofReal_ofNat] using h.1
  have hn : AnalyticOnNhd ℂ (secondSide E M z) U :=
    fun u h => analytic_secondSide_near E M hz hz' u (near_of_ball h.1 h.2)
  have hg : diskSum b 100 z =ᶠ[𝓝 (100 : ℂ)] secondSide E M z :=
    (eventually_mem_set.mpr (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))).mono ha
  exact hd.eqOn_of_preconnected_of_eventuallyEq hn hu.isPreconnected h₀ hg ⟨ht,ht'⟩

theorem agree_diagonal (E : ShortCurve) (M : ℕ) [NeZero M] (h8 : 8 ∣ M)
    {b : ℕ → ℂ → ℂ} {C : ℝ} (hs : StripSeries b 12 (100+1/16) C)
    (ha : ∀ z : ℂ, 10 < z.re → z.re ≤ 12 → ∀ t ∈ ball (100 : ℂ) 1,
      diskSum b 100 z t = secondSide E M z t) :
    ∀ t : ℂ, 10 < t.re → t.re < 12 → dist t (100 : ℂ) < (100 + 1/16 : ℝ) →
      diskSum b 100 t t = diagonal E M t := by
  intro t ht ht' h
  exact (agree_near E M hs ht ht'.le (ha t ht ht'.le) h (by linarith)).trans
    (second_diagonal E M h8 t)

#print axioms analytic_secondFactor
#print axioms ball_subset_nearT
#print axioms analytic_secondSide_near
#print axioms agree_near
#print axioms agree_diagonal

end PrimeTwists.Moment
