import MACoeff

/-!
# Convergence and holomorphy of the symmetric correction

On one open region containing both required ranges, every local deviation
is bounded by 9 p^(-3/2). This gives a bound independent of the primes
omitted from the product, as well as locally uniform convergence.
-/

noncomputable section
namespace PrimeTwists.Moment
open Filter Topology
open scoped Classical

/-- The growth in the two opposite powers of p is absorbed by the adjustment. -/
def SymRegion (z t : ℂ) : Prop :=
  -(1/8) < t.re ∧ |z.re| < 1/2 + 2*t.re

theorem symRegion_large {z t : ℂ} (hz : |z.re| ≤ 12) (ht : 70 < t.re) :
    SymRegion z t := by
  constructor <;> linarith

theorem symRegion_small {z t : ℂ} (hz : |z.re| ≤ 1/16) (ht : -(1/8) < t.re) :
    SymRegion z t := by
  exact ⟨ht, by linarith⟩

/-- Keep the t-dependence of the decay for use on the wider strip. -/
private theorem adjust_sharp {p : ℕ} (hp : p.Prime) {t : ℂ} (ht : -(1/8) < t.re) :
    ‖adjust p t‖ ≤ 2 * (p : ℝ) ^ (-(2 + 2*t.re)) := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have hh : (p : ℝ) ≤ (p : ℝ) ^ (2 + 2*t.re) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)) (by linarith)
      (show (1 : ℝ) ≤ 2 + 2*t.re by linarith)
  have h₁ : (p : ℝ) ^ (2 + 2*t.re) / 2 ≤ ‖1 + (p : ℂ) ^ (2 + 2*t)‖ := by
    have h := norm_sub_norm_le ((p : ℂ) ^ (2 + 2*t)) (-1)
    rw [sub_neg_eq_add, add_comm _ (1 : ℂ), norm_neg, norm_one,
      Complex.norm_natCast_cpow_of_pos hp.pos] at h
    norm_num [Complex.mul_re] at h
    linarith
  rw [adjust, norm_inv, Real.rpow_neg hp₀.le, ← div_eq_mul_inv]
  simpa only [one_div, inv_div] using one_div_le_one_div_of_le (by positivity) h₁

private theorem coeff_ratio (E : ShortCurve) {p : ℕ} (hp : p.Prime) :
    ‖coeffE E p / p‖ ≤ 2 := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have h₀ : ‖coeffE E p‖ ≤ 2 * Real.sqrt p := by
    simpa [coeffE, one_add_one_eq_two] using prime_bound E p hp 1
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp₀]
  exact h₀.trans (by gcongr; exact Real.sqrt_le_iff.mpr ⟨hp₀.le, by nlinarith⟩)

theorem symFactor_bound (E : ShortCurve) (d : ℕ) {p : ℕ} (hp : p.Prime)
    {z t : ℂ} (h : SymRegion z t) :
    ‖symFactor E d p z t - 1‖ ≤ 9 * (p : ℝ)^(-(3/2) : ℝ) := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have hj : ‖(jacobiSym (d:ℤ) p : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy d p with he|he|he <;> simp [he]
  have h₁ : ‖(p:ℂ)^(-(3+2*t))‖ ≤ (p:ℝ)^(-(3/2) : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_le_rpow_of_exponent_le hp₁
    norm_num [Complex.mul_re]
    linarith [h.1]
  have h₂ : ‖(p:ℂ)^z + (p:ℂ)^(-z)‖ ≤ 2 * (p:ℝ)^(1/2 + 2*t.re) := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.norm_natCast_cpow_of_pos hp.pos,
      Complex.neg_re, two_mul]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le hp₁ ((le_abs_self _).trans h.2.le))
      (Real.rpow_le_rpow_of_exponent_le hp₁ ((neg_le_abs _).trans h.2.le))
  have h₃ : ‖adjust p t * (coeffE E p / p) * (jacobiSym (d:ℤ) p : ℂ) *
      ((p:ℂ)^z + (p:ℂ)^(-z))‖ ≤ 8 * (p : ℝ)^(-(3/2) : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (mul_le_mul (adjust_sharp hp h.1) (coeff_ratio E hp)
      (norm_nonneg _) (by positivity)) hj (norm_nonneg _) (by positivity)) h₂
      (norm_nonneg _) (by positivity)).trans ?_
    rw [show (-(3/2) : ℝ) = -(2+2*t.re) + (1/2+2*t.re) by ring,
      Real.rpow_add hp₀ (-(2+2*t.re)) (1/2+2*t.re)]
    exact le_of_eq (by ring)
  rw [symFactor, sub_right_comm, add_sub_cancel_left]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₃).trans (le_of_eq (by ring)))

private def majorant (p : Nat.Primes) : ℝ := 9 * (p.val : ℝ)^(-(3/2) : ℝ)

private theorem majorant_summable : Summable majorant :=
  ((Real.summable_nat_rpow.mpr (show (-(3/2) : ℝ) < -1 by norm_num)).subtype
    Nat.Prime).mul_left 9

private def factor (E : ShortCurve) (M d : ℕ) (p : Nat.Primes) (z t : ℂ) : ℂ :=
  if p.val ∣ M*d then 1 else symFactor E d p.val z t

private theorem factor_bound (E : ShortCurve) (M d : ℕ) (p : Nat.Primes)
    {z t : ℂ} (h : SymRegion z t) : ‖factor E M d p z t - 1‖ ≤ majorant p := by
  unfold factor
  split
  · simp only [sub_self, norm_zero, majorant]
    positivity
  · exact symFactor_bound E d p.property h

theorem hasProd_symProduct (E : ShortCurve) (M d : ℕ) {z t : ℂ} (h : SymRegion z t) :
    HasProd (fun p : Nat.Primes => if p.val ∣ M*d then 1 else symFactor E d p.val z t)
      (symProduct E M d z t) := by
  have hs : Summable fun p : Nat.Primes => ‖factor E M d p z t - 1‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => factor_bound E M d p h)
      majorant_summable
  have hm := multipliable_one_add_of_summable hs
  simp only [add_sub_cancel] at hm
  exact hm.hasProd

theorem symProduct_bound (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M d : ℕ) (z t : ℂ), SymRegion z t → ‖symProduct E M d z t‖ ≤ C := by
  refine ⟨Real.exp (∑' p, majorant p), Real.exp_pos _, ?_⟩
  intro M d z t h
  have ht : Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, factor E M d p z t)
      atTop (𝓝 (symProduct E M d z t)) := hasProd_symProduct E M d h
  apply le_of_tendsto ht.norm
  refine .of_forall fun s => ?_
  rw [norm_prod]
  refine le_trans ?_ (Real.exp_le_exp.mpr (majorant_summable.sum_le_tsum s
    (fun p _ => by unfold majorant; positivity)))
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  have hb := norm_add_le (factor E M d p z t - 1) 1
  rw [sub_add_cancel, norm_one] at hb
  exact hb.trans ((add_le_add_left (factor_bound E M d p h) 1).trans (Real.add_one_le_exp _))

theorem symProduct_neg (E : ShortCurve) (M d : ℕ) (z t : ℂ) :
    symProduct E M d (-z) t = symProduct E M d z t := by
  unfold symProduct
  refine tprod_congr fun p => ?_
  simp only [symFactor, neg_neg, add_comm ((p.val : ℂ)^(-z)) ((p.val : ℂ)^z)]

/-- Holomorphic variation along a common complex parameter. -/
private theorem factor_analytic (E : ShortCurve) (M d : ℕ) (p : Nat.Primes)
    {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : SymRegion (f x) (g x)) :
    AnalyticAt ℂ (fun u => factor E M d p (f u) (g u)) x := by
  have hsl : (p.val : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using p.property.pos))
  by_cases hp : p.val ∣ M*d
  · simp only [factor, ite_eq_left hp]
    exact analyticAt_const
  simp only [factor, ite_eq_right hp, symFactor]
  refine AnalyticAt.sub (AnalyticAt.add analyticAt_const
    (AnalyticAt.cpow analyticAt_const ?_ hsl)) ?_
  · exact (analyticAt_const.add (analyticAt_const.mul hg)).neg
  · exact ((((analytic_adjust p.property h.1.le).comp hg).mul analyticAt_const).mul
      analyticAt_const).mul ((AnalyticAt.cpow analyticAt_const hf hsl).add
        (AnalyticAt.cpow analyticAt_const hf.neg hsl))

theorem analytic_symProduct_comp (E : ShortCurve) (M d : ℕ)
    {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : SymRegion (f x) (g x)) :
    AnalyticAt ℂ (fun u => symProduct E M d (f u) (g u)) x := by
  have hr : ∀ᶠ u in 𝓝 x, SymRegion (f u) (g u) := by
    have hfr := Complex.continuous_re.continuousAt.comp hf.continuousAt
    have hgr := Complex.continuous_re.continuousAt.comp hg.continuousAt
    exact (hgr.eventually (lt_mem_nhds h.1)).and
      (hfr.abs.eventually_lt (continuousAt_const.add (continuousAt_const.mul hgr)) h.2)
  obtain ⟨U,hU,hUo,hx⟩ := mem_nhds_iff.mp ((hr.and hf.eventually_analyticAt).and
    hg.eventually_analyticAt)
  let F (p : Nat.Primes) (u : ℂ) := factor E M d p (f u) (g u)
  have ha (p : Nat.Primes) : AnalyticOnNhd ℂ (F p) U := by
    intro u hu
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hU hu
    exact factor_analytic E M d p h₂ h₃ h₁
  have ht : HasProdLocallyUniformlyOn F (fun u => ∏' p, F p u) U := by
    refine hasProdLocallyUniformlyOn_of_forall_compact hUo fun K hKU hK => ?_
    have ht := majorant_summable.hasProdUniformlyOn_one_add
      (f := fun p u => F p u - 1) hK
      (.of_forall fun p u hu => factor_bound E M d p (hU (hKU hu)).1.1)
      (fun p => ((ha p).differentiableOn.continuousOn.mono hKU).sub continuousOn_const)
    simpa only [add_sub_cancel] using ht
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at ht
  refine (ht.differentiableOn (.of_forall fun s => ?_) hUo).analyticOnNhd hUo x hx
  simpa only [Finset.prod_fn] using DifferentiableOn.finsetProd
    (u := s) (f := F) (fun p _ => (ha p).differentiableOn)

theorem analytic_symProduct_left (E : ShortCurve) (M d : ℕ) {z t : ℂ}
    (h : SymRegion z t) : AnalyticAt ℂ (fun x => symProduct E M d x t) z :=
  analytic_symProduct_comp E M d analyticAt_id analyticAt_const h

theorem analytic_symProduct_right (E : ShortCurve) (M d : ℕ) {z t : ℂ}
    (h : SymRegion z t) : AnalyticAt ℂ (symProduct E M d z) t :=
  analytic_symProduct_comp E M d analyticAt_const analyticAt_id h

#print axioms hasProd_symProduct
#print axioms symProduct_bound
#print axioms symProduct_neg
#print axioms analytic_symProduct_left
#print axioms analytic_symProduct_right

end PrimeTwists.Moment
