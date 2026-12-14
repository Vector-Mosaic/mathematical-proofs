import MGComplete
import MWArch
import MSetup

/-!
# The central germ in the absence of a split twist

A failure of split nonvanishing picks a single curve and a finite set T.
The sign is determined by the modular form. At every larger modulus the
active twists split at T. Only the squarefree kernel 1 can then contribute
a value or a first derivative to the central germ.
-/

noncomputable section
namespace PrimeTwists.Moment
open TauCeti UpperHalfPlane Filter
open scoped Classical Topology

/-- Exact negation of the conclusion for one curve, local set and sign. -/
def noSeed (E : ShortCurve) (T : Finset ℕ) (ε : ℤˣ) : Prop :=
  ¬ ∃ (b : ℕ) (hb : (b : ℚ) ≠ 0) (g : ℂ → ℂ),
    1 < b ∧ Squarefree b ∧ localClass T 1 b ∧ Continues (E.twist b hb) g ∧
    (ε = 1 → g 1 ≠ 0) ∧ (ε = -1 → deriv g 1 ≠ 0)

variable {w : ShortCurve → ℤˣ}

theorem counterexample (h : ModularInput conductor w) (hf : ¬ Seed.SplitNonvanishing conductor) :
    ∃ (E : ShortCurve) (T : Finset ℕ), (∀ p ∈ T, p.Prime) ∧ 2 ∈ T ∧
      (conductor E).primeFactors ⊆ T ∧ noSeed E T (w E) := by
  by_contra hex
  apply hf
  intro E f ε hc hfe T ht h2 hn
  obtain ⟨hN,g,_,hq,hw⟩ := h E
  have hg := continues_of_modular_coefficients g E hq
  have he : w E = ε := by
    rw [hc.unique hg] at hfe
    apply (functionalEquation_of_fricke g hw).sign_unique hfe hg.1
    apply CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero g _ (n := 1)
    simp [hq 1 one_ne_zero]
  subst ε
  by_contra hno
  exact hex ⟨E,T,ht,h2,hn,hno⟩

/-- The right-hand series of an arbitrary continuation agrees with the cusp
form on the full half-plane of absolute convergence used here. -/
private theorem dirichlet_sum (h : ModularInput conductor w) (E : ShortCurve)
    {g : ℂ → ℂ} (hg : Continues E g) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ => (E.model.LFunction n : ℂ) * (n:ℂ)^(-s)) (g s) := by
  obtain ⟨hN,f,_,hq,_⟩ := h E
  rw [hg.unique (continues_of_modular_coefficients f E hq)]
  have hcoeff (n : ℕ) : (qExpansion 1 f).coeff n = (E.model.LFunction n : ℂ) := by
    by_cases hn : n = 0
    · subst n
      rw [CuspFormClass.qExpansion_coeff_zero f one_pos (one_mem_strictPeriods_Gamma1_map _)]
      simp
    exact hq n hn
  simpa [hcoeff, Complex.cpow_neg, div_eq_mul_inv] using
    CuspForm.hasSum_L (by decide : (0 : ℤ) < 2) f (s := s) (by norm_num; linarith)

private theorem dirichlet_twist (h : ModularInput conductor w) (E : ShortCurve)
    {b : ℕ} {hb : (b : ℚ) ≠ 0} (hsq : Squarefree b) (hc : b.Coprime (conductor E))
    (h4 : (b : ℤ) ≡ 1 [ZMOD 4]) {g : ℂ → ℂ} (hg : Continues (E.twist b hb) g)
    {s : ℂ} (hs : 2 < s.re) :
    g s = ∑' n : ℕ, coeffE E n * (kroneckerSym (b:ℤ) n : ℂ) * (n : ℂ)^(-s) := by
  symm
  apply HasSum.tsum_eq
  apply (dirichlet_sum h _ hg hs).congr_fun
  intro n
  have ht : (E.twist b hb).model.LFunction n = kroneckerSym b n * E.model.LFunction n := by
    simpa only [Int.cast_natCast] using E.twist_LFunction_of_coprime
      (d := (b : ℤ)) (by exact_mod_cast hb) (Int.squarefree_natCast.mpr hsq) h4 hc n
  rw [ht, Int.cast_mul, mul_comm (kroneckerSym b n : ℂ)]
  rfl

private theorem even_center {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (he : ∀ z, H z = H (-z)) : deriv H 0 = 0 := by
  have h := hH.differentiableAt.hasDerivAt
  have h' := h.comp_of_eq 0 (hasDerivAt_id' (0 : ℂ)).fun_neg (neg_zero.symm)
  apply CharZero.eq_neg_self_iff.mp
  simpa using h.unique (h'.congr_of_eventuallyEq (Eventually.of_forall he))

private theorem given_center (E : ShortCurve) {b : ℕ} (hb : b ≠ 0)
    {g H : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (hg0 : g 1 = 0) (hg1 : deriv g 1 = 0)
    (he : ∀ z : ℂ, -1 < z.re → H z = (b : ℂ)^z * arch E z * g (1+z)) :
    deriv H 0 = 0 := by
  have hq : DifferentiableAt ℂ (fun z : ℂ => (b : ℂ)^z * arch E z) 0 :=
    (differentiableAt_id.const_cpow (.inl (Nat.cast_ne_zero.mpr hb))).mul
      (analytic_arch E (by simp)).differentiableAt
  have hl := hg.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id' (0 : ℂ)).const_add 1) (add_zero _).symm
  have hv := hq.hasDerivAt.mul hl
  have hx : H =ᶠ[𝓝 0] fun z : ℂ => (b : ℂ)^z * arch E z * g (1+z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by simp : -1 < (0 : ℂ).re))] with z hz using he z hz
  simpa [hg0,hg1] using (hv.congr_of_eventuallyEq hx).deriv

/-- In the even case reflection kills the derivative. In the odd case it
kills the value, so the derivative of the prefactor does not contribute. -/
private theorem noSeed.double {E : ShortCurve} {T : Finset ℕ} {ε : ℤˣ}
    (hno : noSeed E T ε) {b : ℕ} {hb : (b : ℚ) ≠ 0} (hsq : Squarefree b)
    (hl : localClass T 1 b) (hne : b ≠ 1)
    {g H : ℂ → ℂ} (hg : Continues (E.twist b hb) g) (hH : AnalyticAt ℂ H 0)
    (hfe : ∀ z, H z = ((ε : ℤ) : ℂ) * H (-z))
    (he : ∀ z : ℂ, -1 < z.re → H z = (b : ℂ)^z * arch E z * g (1+z)) :
    H 0 = 0 ∧ deriv H 0 = 0 := by
  have hb0 := hsq.ne_zero
  have hbig : 1 < b := by omega
  have hc : H 0 = g 1 := by simpa [arch_zero] using he 0 (by simp)
  have hbad : (1 : ℤˣ) ≠ -1 := by decide
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hv : g 1 = 0 := by
      by_contra hv
      exact hno ⟨b,hb,g,hbig,hsq,hl,hg,fun _ => hv,fun hs => (hbad hs).elim⟩
    exact ⟨hc.trans hv, even_center hH (fun z => by simpa using hfe z)⟩
  · have hv : H 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa using hfe 0)
    have hd : deriv g 1 = 0 := by
      by_contra hd
      exact hno ⟨b,hb,g,hbig,hsq,hl,hg,fun hs => (hbad hs.symm).elim,fun _ => hd⟩
    exact ⟨hv, given_center E hb0 (hg.analyticAt 1) (hc.symm.trans hv) hd he⟩

/-- The modulus can be enlarged after the exceptional local set is known.
No condition on the value or first derivative of the trivial twist is used. -/
theorem central_completions (h : ModularInput conductor w) (E : ShortCurve)
    (T : Finset ℕ) (hno : noSeed E T (w E)) (M : ℕ) [NeZero M]
    (h8 : 8 ∣ M) (hN : conductor E ∣ M) (hT : T ⊆ M.primeFactors) :
    ∃ G, Completions E M (w E) G ∧
      ∀ b : ℕ, active M b → b ≠ 1 → G b 0 = 0 ∧ deriv (G b) 0 = 0 := by
  obtain ⟨C,hC,htwist⟩ := twist_completion h E
  have hactive (b : ℕ) (ha : active M b) : ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H Set.univ ∧
      (∀ z, H z = ((w E : ℤ) : ℂ) * H (-z)) ∧
      (∀ z : ℂ, |z.re| ≤ 12 → ‖H z‖ ≤ C * (b : ℝ)^40) ∧
      (∀ z : ℂ, 10 < z.re → H z = (b:ℂ)^z * arch E z *
        ∑' n : ℕ, coeffE E n * (kroneckerSym (b:ℤ) n : ℂ) * (n:ℂ)^(-(1+z))) ∧
      (b ≠ 1 → H 0 = 0 ∧ deriv H 0 = 0) := by
    have hl := weight_localClass h8 ha.2
    have split {U : Finset ℕ} (hu : U ⊆ M.primeFactors) : localClass U 1 b :=
      ⟨hl.1, fun p hp => hl.2 p (hu hp)⟩
    have hc := Nat.Coprime.of_dvd_right hN (weight_coprime ha.2)
    obtain ⟨g,H,hg,hH,hfe,hval,hbd⟩ :=
      htwist b (Nat.cast_ne_zero.mpr ha.1.ne_zero) ha.1
        (split (Nat.primeFactors_mono hN (NeZero.ne M)))
    have he (z : ℂ) (hz : -1 < z.re) : H z = (b:ℂ)^z * arch E z * g (1+z) := by
      rw [hval z hz, arch, ← mul_assoc]
    refine ⟨H,hH,hfe,hbd,?_,fun hne => hno.double ha.1 (split hT) hne hg
      (hH 0 (Set.mem_univ _)) hfe he⟩
    intro z hz
    rw [he z (by linarith), dirichlet_twist h E ha.1 hc (hl.1.of_dvd (by decide))
      hg (by simp; linarith)]
  choose! G hG using hactive
  exact ⟨G, ⟨fun b ha => (hG b ha).1, fun b ha => (hG b ha).2.1,
    ⟨C,hC,fun b ha => (hG b ha).2.2.1⟩, fun b ha => (hG b ha).2.2.2.1⟩,
    fun b ha => (hG b ha).2.2.2.2⟩

#print axioms counterexample
#print axioms central_completions

end PrimeTwists.Moment
