module

public import PrimeTwists.Pairing
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation

@[expose] public section

/-!
# Weight-two modularity and the analytic inputs

At level Γ₁(N) the cusp at infinity has width one. Thus the holomorphic
continuation of the coefficient Dirichlet series is exactly Mathlib's
`ModularForm.L`. TauCeti's Fricke completion differs from the completion
in the pairing only by the constant √N/(2π). The Fricke eigenvalue is
the negative of the root number because the weight is two.
-/

namespace PrimeTwists

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups Topology

/-- The modularity input requires trivial nebentypus and specifies all positive
Dirichlet coefficients, including those at primes of bad reduction. -/
def ModularInput (N : ShortCurve → ℕ) (w : ShortCurve → ℤˣ) : Prop :=
  ∀ E : ShortCurve, ∃ (_ : NeZero (N E)) (g : CuspForm ((Gamma1 (N E)).map (mapGL ℝ)) 2),
    g ∈ cuspFormCharSpace 2 1 ∧
    (∀ n : ℕ, n ≠ 0 → (qExpansion 1 g).coeff n = (E.model.LFunction n : ℂ)) ∧
      normalizedFrickeOperatorCusp 2 g = (-((w E : ℤ) : ℂ)) • g

section WeightTwo

variable {N : ℕ} [NeZero N] (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)

/-- The value is the actual sum on Re(s) > 2. -/
private theorem hasSum_weightTwo (s : ℂ) (hs : 2 < s.re) :
    LSeriesHasSum (fun n => (qExpansion 1 g).coeff n) s
      (ModularForm.L (by decide : (0 : ℤ) < 2) g s) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  rw [LSeriesHasSum, funext (LSeries.term_of_ne_zero' hs0 _)]
  simpa using CuspForm.hasSum_L (by decide : (0 : ℤ) < 2) g (s := s) (by norm_num; linarith)

omit [NeZero N] in
/-- The first coefficient is already fixed by the curve's Euler product. -/
theorem qExpansion_coeff_one_of_modular_coefficients (E : ShortCurve)
    (hq : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 g).coeff n = (E.model.LFunction n : ℂ)) :
    (qExpansion 1 g).coeff 1 = 1 := by
  simp [hq 1 one_ne_zero]

/-- Matching positive coefficients give the continuation of the curve's series. -/
theorem continues_of_modular_coefficients (E : ShortCurve)
    (hq : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 g).coeff n = (E.model.LFunction n : ℂ)) :
    Continues E (ModularForm.L (by decide : (0 : ℤ) < 2) g) := by
  refine ⟨Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (CuspForm.differentiable_L _ g), 2, ?_⟩
  intro s hs
  exact (LSeriesHasSum_congr (f := fun n => (qExpansion 1 g).coeff n) s _
    (fun {n} hn => hq n hn)).mp (hasSum_weightTwo g s hs)

private theorem scale_ne_zero (N : ℕ) [NeZero N] :
    ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))) Real.two_pi_pos).ne'

/-- The two normalizations differ by a fixed nonzero scalar. The restriction
Re(s) > 0 keeps the formula for L away from the poles of Gamma. -/
theorem frickeCompletedL_eq_scale_mul (s : ℂ) (hs : 0 < s.re) :
    CuspForm.frickeCompletedL g (N.toPNat (NeZero.pos N)) s =
      ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) *
        completedL N (ModularForm.L (by decide : (0 : ℤ) < 2) g) s := by
  have hpow : ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ s =
      (N : ℂ) ^ (s / 2) / (2 * (Real.pi : ℂ)) ^ s := by
    rw [Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg (Real.sqrt_nonneg _) Real.two_pi_pos.le,
      Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.ofReal_natCast,
      show s / 2 = ((1 / 2 : ℝ) : ℂ) * s by push_cast; ring,
      Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  have hπ : (2 * (Real.pi : ℂ)) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast Real.two_pi_pos.ne'))
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  have hscale := scale_ne_zero N
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ (by decide), completedL,
    ModularForm.L_apply_of_ne_zero _ g (Complex.ne_zero_of_re_pos hs), Complex.Gammaℂ_def,
    Complex.cpow_neg, Complex.cpow_sub _ _ hscale, Complex.cpow_one, hpow]
  change (N : ℂ) ^ (s / 2) * _ = _
  field_simp

private theorem fricke_eq {a : ℂ}
    (ha : normalizedFrickeOperatorCusp 2 g = a • g)
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 2) :
    completedL N (ModularForm.L (by decide : (0 : ℤ) < 2) g) s =
      -a * completedL N (ModularForm.L (by decide : (0 : ℤ) < 2) g) (2 - s) := by
  have ht : 0 < (2 - s).re := by simp; linarith
  have he := CuspForm.frickeCompletedL_functional_equation_gamma1 g (2 - s)
  rw [ha, CuspForm.frickeCompletedL_smul, Int.cast_ofNat, sub_sub_cancel,
    frickeCompletedL_eq_scale_mul g s hs, frickeCompletedL_eq_scale_mul g (2 - s) ht] at he
  apply mul_left_cancel₀ (scale_ne_zero N)
  rw [he]
  norm_num [Complex.I_sq]
  ring

/-- In weight two the factor i² changes the Fricke eigenvalue into its negative. -/
theorem functionalEquation_of_fricke {w : ℤˣ}
    (hw : normalizedFrickeOperatorCusp 2 g = (-((w : ℤ) : ℂ)) • g) :
    FunctionalEquation (ModularForm.L (by decide : (0 : ℤ) < 2) g) N w := by
  exact ⟨NeZero.pos N, by simpa only [neg_neg] using fricke_eq g hw⟩

end WeightTwo

/-- Obtain one global choice of entire continuations and their functional equations. -/
theorem ModularInput.exists_L {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}
    (h : ModularInput N w) :
    ∃ L : ShortCurve → ℂ → ℂ, (∀ E, Continues E (L E)) ∧
      ∀ E, FunctionalEquation (L E) (N E) (w E) := by
  have hsingle (E : ShortCurve) : ∃ f : ℂ → ℂ, Continues E f ∧
      FunctionalEquation f (N E) (w E) := by
    obtain ⟨_, g, _, hq, hw⟩ := h E
    exact ⟨_, continues_of_modular_coefficients g E hq, functionalEquation_of_fricke g hw⟩
  choose L hL hFE using hsingle
  exact ⟨L, hL, hFE⟩

section Uniqueness

variable {N M : ℕ}

/-- Eliminate the reflected value from the two equations. The coefficient
of Γ(s)f(s) at the center is the difference of the signs, even if the
conductor scales differ. A nonzero difference would therefore force f to
vanish on a neighborhood, including when f has a zero at the center. -/
private theorem root_factor_unique [NeZero N] [NeZero M] {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hne : f ≠ 0) {w v : ℂ}
    (hN : ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N f s = w * completedL N f (2 - s))
    (hM : ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL M f s = v * completedL M f (2 - s)) :
    w = v := by
  by_contra hwv
  let A (n : ℕ) (s : ℂ) := ((Real.sqrt n / (2 * Real.pi) : ℝ) : ℂ) ^ (s - 1)
  let c (s : ℂ) := w * A N (2 - s) * A M s - v * A M (2 - s) * A N s
  have hA (n : ℕ) [NeZero n] : Continuous (A n) :=
    (continuous_id.sub continuous_const).const_cpow (.inl (scale_ne_zero n))
  have hc : Continuous c :=
    (continuous_const.mul ((hA N).comp (continuous_const.sub continuous_id)) |>.mul (hA M)).sub
      (continuous_const.mul ((hA M).comp (continuous_const.sub continuous_id)) |>.mul (hA N))
  have hc1 : c 1 ≠ 0 := by
    simpa [c, A, show (2 : ℂ) - 1 = 1 by norm_num] using sub_ne_zero.mpr hwv
  have hstrip : {s : ℂ | 0 < s.re ∧ s.re < 2} ∈ 𝓝 (1 : ℂ) := by
    have hU : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 2} :=
      isOpen_Ioo.preimage Complex.continuous_re
    exact hU.mem_nhds (by norm_num)
  apply hne
  apply hf.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 1)
  filter_upwards [hc.continuousAt.eventually_ne hc1, hstrip] with s hcs hs
  have hprod : c s * (Complex.Gamma s * f s) = 0 := by
    dsimp only [c]
    rw [sub_mul, mul_assoc (w * _), mul_assoc (v * _),
      ← mul_assoc (A M s), ← mul_assoc (A N s)]
    change w * A N (2 - s) * completedL M f s - v * A M (2 - s) * completedL N f s = 0
    rw [hM s hs.1 hs.2, hN s hs.1 hs.2]
    dsimp only [completedL, A]
    ring
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcs)).resolve_left
    (Complex.Gamma_ne_zero_of_re_pos hs.1)

/-- A nonzero entire function has at most one root number, even among
functional equations at different positive levels. -/
theorem FunctionalEquation.sign_unique {f : ℂ → ℂ} {w v : ℤˣ}
    (hN : FunctionalEquation f N w) (hM : FunctionalEquation f M v)
    (hf : AnalyticOnNhd ℂ f Set.univ) (hne : f ≠ 0) : w = v := by
  let : NeZero N := ⟨hN.1.ne'⟩
  let : NeZero M := ⟨hM.1.ne'⟩
  exact Units.ext (Int.cast_injective (α := ℂ) (root_factor_unique hf hne hN.2 hM.2))

variable [NeZero N] [NeZero M] (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
  (h : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)

/-- Equality of all positive coefficients determines a Fricke eigenvalue
provided the first coefficient is nonzero. The levels need not be identified. -/
theorem fricke_eigenvalue_unique {a b : ℂ}
    (ha : normalizedFrickeOperatorCusp 2 g = a • g)
    (hb : normalizedFrickeOperatorCusp 2 h = b • h)
    (hq : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 g).coeff n = (qExpansion 1 h).coeff n)
    (hne : (qExpansion 1 g).coeff 1 ≠ 0) : a = b := by
  have hpos : (0 : ℤ) < 2 := by decide
  have hg := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (CuspForm.differentiable_L hpos g)
  have hh := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (CuspForm.differentiable_L hpos h)
  have hL : ModularForm.L hpos g = ModularForm.L hpos h := by
    apply hg.eq_of_eventuallyEq hh (z₀ := 3)
    have hU : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hU] with s hs
    exact ((LSeriesHasSum_congr
      (f := fun n => (qExpansion 1 g).coeff n) (g := fun n => (qExpansion 1 h).coeff n)
      s _ (fun {n} hn => hq n hn)).mp (hasSum_weightTwo g s hs)).unique (hasSum_weightTwo h s hs)
  have hnonzero : ModularForm.L hpos g ≠ 0 :=
    CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero g hpos (n := 1) (by simpa using hne)
  have hfb := fricke_eq h hb
  rw [← hL] at hfb
  exact neg_injective (root_factor_unique hg hnonzero (fricke_eq g ha) hfb)

/-- Specialization to unit root numbers and the weight-two sign convention. -/
theorem fricke_sign_unique {w v : ℤˣ}
    (hw : normalizedFrickeOperatorCusp 2 g = (-((w : ℤ) : ℂ)) • g)
    (hv : normalizedFrickeOperatorCusp 2 h = (-((v : ℤ) : ℂ)) • h)
    (hq : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 g).coeff n = (qExpansion 1 h).coeff n)
    (hne : (qExpansion 1 g).coeff 1 ≠ 0) : w = v :=
  Units.ext (Int.cast_injective (α := ℂ)
    (neg_injective (fricke_eigenvalue_unique g h hw hv hq hne)))

end Uniqueness

#print axioms qExpansion_coeff_one_of_modular_coefficients
#print axioms continues_of_modular_coefficients
#print axioms frickeCompletedL_eq_scale_mul
#print axioms functionalEquation_of_fricke
#print axioms ModularInput.exists_L
#print axioms FunctionalEquation.sign_unique
#print axioms fricke_eigenvalue_unique
#print axioms fricke_sign_unique

end PrimeTwists
