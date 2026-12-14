import GQResidue

/-!
# Periodic continuation of the reflected coefficients

For each residue class containing an admissible squarefree index, keep the
analytic function supplied by one such index. The function is independent
of the choice by the residue formula. Use zero on the remaining classes.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

private theorem analytic_phase {M : ℕ} (ψ : DirichletCharacter ℂ M)
    [NeZero ψ.conductor] (k : ℕ) [NeZero k] (r l : ℕ) (z : ℂ) :
    AnalyticOnNhd ℂ (fun t => phase ψ k r l (1+t-z)) (farT z) := by
  intro t ht
  have hs : AnalyticAt ℂ (fun t => 1+t-z) t :=
    (analyticAt_const.add analyticAt_id).sub analyticAt_const
  have hK := (differentiableOn_K (primitiveTwist ψ k).Even).analyticOnNhd
    (isOpen_lt Complex.continuous_re continuous_const) (1+t-z) ht.2
  exact (((hK.comp_of_eq hs rfl).mul analyticAt_const).mul analyticAt_const).mul
    ((analyticAt_trim (primitiveTwist ψ k) (M*r) (1+t-z)).comp_of_eq hs rfl)

private theorem phase_bound (M : ℕ) [NeZero M] (h8 : 8 ∣ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : DirichletCharacter ℂ M) [NeZero ψ.conductor]
      (z : ℂ), z.re = 12 → ∀ (k : ℕ) [NeZero k] (r l : ℕ), 0 < r →
      Squarefree k → (k*r).Coprime M → ∀ t ∈ farT z,
      ‖phase ψ k r l (1+t-z)‖ ≤ C * Real.exp (C * ‖z‖) * (r:ℝ)^13 := by
  obtain ⟨A, hA, hstrip⟩ := K_strip
  let C := max 3 (A * Real.exp (3 * 202) * (M:ℝ)^13)
  have hC : 3 ≤ C := le_max_left _ _
  have hD : A * Real.exp (3 * 202) * (M:ℝ)^13 ≤ C := le_max_right _ _
  have hc : 0 < C := by linarith
  refine ⟨C, hc, ?_⟩
  intro ψ _ z hz k _ r l hr hs hcop t ht
  have hl : -12 ≤ (1+t-z).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.one_re, hz]
    linarith [ht.1.1]
  have hu : (1+t-z).re ≤ 1/2 := by linarith [ht.2]
  have hn : ‖1+t-z‖ ≤ 202 + ‖z‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith [ht.1.2]
  have hprim := primitiveTwist_isPrimitive ψ (odd_of_coprime_phase h8 hcop) hs
    (Nat.coprime_mul_iff_left.mp hcop).1.symm
  have hK := hstrip (primitiveTwist ψ k).Even _ hl hu
  have hξ := (primitiveTwist ψ k)⁻¹.norm_le_one l
  have htrim := norm_trim_le (primitiveTwist ψ k) (mul_pos (NeZero.pos M) hr)
    (n := 12) (w := 1+t-z) (by simpa only [Nat.cast_ofNat] using hl)
  unfold phase
  dsimp only
  rw [norm_mul, norm_mul, norm_mul, DirichletCharacter.norm_rootNumber hprim, mul_one]
  calc
    _ ≤ A * Real.exp (3 * ‖1+t-z‖) * 1 * ((M*r:ℕ):ℝ)^(12+1) := by gcongr
    _ ≤ A * Real.exp (3 * (202+‖z‖)) * 1 * ((M*r:ℕ):ℝ)^(12+1) := by gcongr
    _ = (A * Real.exp (3 * 202) * (M:ℝ)^13) * Real.exp (3*‖z‖) * (r:ℝ)^13 := by
      rw [mul_add, Real.exp_add, Nat.cast_mul, mul_pow]
      ring
    _ ≤ _ := by gcongr

/-- A uniform analytic periodic extension, including the vanishing on
squarefree indices excluded by the original fixed modulus. -/
theorem phase_exists (M : ℕ) [NeZero M] (h8 : 8 ∣ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : DirichletCharacter ℂ M) [NeZero ψ.conductor]
      (z : ℂ), z.re = 12 → ∀ r l : ℕ, 0 < r → 0 < l → ∃ h : ℂ → ℕ → ℂ,
      (∀ k, AnalyticOnNhd ℂ (fun t => h t k) (farT z)) ∧
      (∀ t ∈ farT z, Function.Periodic (h t) (8*M*r*l)) ∧
      (∀ t ∈ farT z, ∀ k, ‖h t k‖ ≤ C * Real.exp (C * ‖z‖) * (r:ℝ)^13) ∧
      (∀ (k : ℕ) [NeZero k], Squarefree k → ∀ t ∈ farT z,
        h t k = if (k*r).Coprime M then phase ψ k r l (1+t-z) else 0) := by
  obtain ⟨C, hC, hbound⟩ := phase_bound M h8
  refine ⟨C, hC, ?_⟩
  intro ψ _ z hz r l hr _
  let P := 8*M*r*l
  have hex (a : ℕ) : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (farT z) ∧
      (∀ t ∈ farT z, ‖f t‖ ≤ C * Real.exp (C * ‖z‖) * (r:ℝ)^13) ∧
      ∀ (k : ℕ) [NeZero k], k % P = a → Squarefree k → ∀ t ∈ farT z,
        f t = if (k*r).Coprime M then phase ψ k r l (1+t-z) else 0 := by
    by_cases ha : ∃ j : ℕ, j % P = a ∧ Squarefree j ∧ (j*r).Coprime M
    · obtain ⟨j, hj, hs, hc⟩ := ha
      have : NeZero j := ⟨hs.ne_zero⟩
      refine ⟨fun t => phase ψ j r l (1+t-z), analytic_phase ψ j r l z,
        hbound ψ z hz j r l hr hs hc, ?_⟩
      intro k _ hk ht t _
      have he : j ≡ k [MOD P] := hj.trans hk.symm
      have hM : j ≡ k [MOD M] := he.of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left M 8) r) l)
      have hd : (k*r).Coprime M := by
        rw [Nat.coprime_iff_gcd_eq_one, ← (hM.mul_right r).gcd_eq]
        exact hc
      rw [ite_eq_left hd]
      exact phase_eq_of_modEq ψ h8 hs ht hc hd he _
    · refine ⟨fun _ => 0, fun _ _ => analyticAt_const, ?_, ?_⟩
      · intro t _
        rw [norm_zero]
        positivity
      · intro k _ hk ht t _
        rw [ite_eq_right (fun h => ha ⟨k, hk, ht, h⟩)]
  choose f hf using hex
  refine ⟨fun t k => f (k % P) t, fun k => (hf _).1, ?_,
    fun t ht k => (hf _).2.1 t ht, fun k _ hk => (hf _).2.2 k rfl hk⟩
  intro t _ k
  change f ((k+P)%P) t = _
  rw [Nat.add_mod_right]

#print axioms phase_exists

end PrimeTwists.Moment
