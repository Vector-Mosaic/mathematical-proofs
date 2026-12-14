module

public import PrimeTwists.Maximum
public import PrimeTwists.ExactSignature
public import PrimeTwists.Deligne
public import PrimeTwists.LatticeExpansion
public import PrimeTwists.ClassDensity

@[expose] public section

/-!
# Exact prime transfer for a weight-two theta product

In the setting of Proposition 6.1, the minimum valuation is equivalent
to the maximum of a two-adic absolute value. We prove exact attainment on
a Chebotarev class. The proof works over the nondiscrete field ℂ₂ without
an algebraicity or integrality hypothesis on the original coefficients.
The external input is the Galois representation theorem for newforms.
-/

noncomputable section
namespace PrimeTwists
open HeckeRing.GL2 UpperHalfPlane TauCeti ComplexAdic
open scoped UpperHalfPlane

/-- The local units, the character-space modular form and its actual
product identity are supplied directly. The level P and fixed multiplier A
can have arbitrary exponents at primes in S. -/
theorem exact_prime_transfer (ι : ℂ →+* B) (deligne : Deligne ι)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (v : Seed.PadicUnits S hS)
    (hsq : ∀ n : ℕ, Seed.AtUnits S hS v n → ¬ IsSquare n)
    {A M P : ℕ} [NeZero P] (hA : 0 < A) (hAS : A.primeFactors ⊆ S)
    (hM : 0 < M) (h8 : 8 ∣ M) (hMS : ∀ p ∈ S, p ∣ M)
    (hP : P.primeFactors = S) {ξ : (ZMod P)ˣ →* ℂˣ}
    (W : modFormCharSpace 2 ξ) (f : ℍ → ℂ) (F : ℕ → ℂ)
    (hW : ⇑W.val = f * LatticeTheta.unary (A * M))
    (hF : ∀ z : ℍ, HasSum (fun n : ℕ => F n * Function.Periodic.qParam 1 z ^ n) (f z))
    (hw : ∃ n, Seed.AtUnits S hS v n ∧ F (A*n) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ n, Seed.AtUnits S hS v n → ‖ι (F (A*n))‖ ≤ r) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ‖ι (F (A*p))‖ = r) := by
  obtain ⟨m, D, hf, hd, hm, hmS, ha⟩ := exact_signature S h2 hS v hsq M h8 hMS
  have hds : D.M.primeFactors = S := by rw [hd, hmS]
  have hd0 : D.M ≠ 0 := (Nat.zero_lt_of_lt D.big).ne'
  have hd₂ : 2 ∣ D.M := (Nat.mem_primeFactors.mp (hds.symm ▸ h2)).2.1
  have hp₂ : 2 ∣ P := (Nat.mem_primeFactors.mp (hP.symm ▸ h2)).2.1
  obtain ⟨e, hAd⟩ := (Nat.exists_dvd_pow_iff hA.ne' hd0).mpr (hds.symm ▸ hAS)
  obtain ⟨j, hPd⟩ := (Nat.exists_dvd_pow_iff (NeZero.ne P) hd0).mpr
    (by rw [hP, hds])
  have hc := LatticeTheta.qExpansion_mul_unary W.val hW hF (Nat.mul_pos hA hM)
  obtain ⟨r, U, t, hu, hq⟩ := modular_rows deligne.attached hp₂ W
  let C : ℕ → B := fun n => ι (F (A*n))
  have hex (n : ℕ) (hn : D.allowed n) :
      thetaMix M C n = ι (∑ i, U i (A*n)) := by
    rw [← hq _ (mul_ne_zero hA.ne' (D.pos n hn).ne'), hc,
      thetaCoeff_at_mul F hA hM (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) h8))
        (Nat.coprime_two_right.mp (hn.1.of_dvd_right hd₂))]
    simp only [thetaMix, C, map_sum]
  obtain ⟨_, E, L, hρ, hmix⟩ := spectrum_of_rows (F := thetaMix M C) hf hA hAd hPd ι ξ U t
    (fun i => (hu i).1) (fun i => (hu i).2) hex
  obtain ⟨n, hn, hne⟩ := hw
  have hnz : C n ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hne
  obtain ⟨a, ha0, hb, hclass⟩ := E.theta_class hρ L hf hM (by rw [hd]; exact hm) C hmix
    ⟨n, (ha n).mpr hn, hnz⟩
  exact ⟨a, ha0, fun k hk => hb k ((ha k).mpr hk),
    hclass.mono fun p _ h => ⟨(ha p).mp h.1, h.2⟩⟩

#print axioms exact_prime_transfer

end PrimeTwists
