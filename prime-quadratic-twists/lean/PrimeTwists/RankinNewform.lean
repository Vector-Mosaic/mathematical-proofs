module

public import PrimeTwists.Modularity
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

@[expose] public section

/-!
# Classical modularity and the Euler recurrence

The normalized newform supplies the cusp form for analytic continuation and the Hecke
relations at every prime. At primes dividing the level the eigenvector
equation for `U_p` gives a recurrence with no quadratic term.
-/

namespace PrimeTwists

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 TauCeti

/-- The weight-two newform of the curve has trivial character and all its
positive Fourier coefficients agree with the curve's Dirichlet coefficients.
Its Fricke eigenvalue is the negative of the root number. -/
def ClassicalModularity (N : ShortCurve → ℕ) (w : ShortCurve → ℤˣ) : Prop :=
  ∀ E : ShortCurve, ∃ (_ : NeZero (N E)) (g : Newform (N E) 2),
    g.χ = 1 ∧
    (∀ n : ℕ, n ≠ 0 → (qExpansion 1 g.toCuspForm).coeff n = (E.model.LFunction n : ℂ)) ∧
      normalizedFrickeOperatorCusp 2 g.toCuspForm = (-((w E : ℤ) : ℂ)) • g.toCuspForm

namespace ClassicalModularity

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}

/-- Forget newness to obtain the form used for analytic continuation. -/
theorem modular (h : ClassicalModularity N w) : ModularInput N w := by
  intro E
  obtain ⟨hN, g, hχ, hq, hw⟩ := h E
  refine ⟨hN, g.toCuspForm, ?_, hq, hw⟩
  rw [← hχ]
  exact g.mem_charSpace

/-- The Euler recurrence for every prime, allowing arbitrary level exponents. -/
theorem recurrence (h : ClassicalModularity N w) (E : ShortCurve) (p : ℕ)
    (hp : p.Prime) (k : ℕ) :
    E.model.LFunction (p ^ (k + 2)) =
      E.model.LFunction p * E.model.LFunction (p ^ (k + 1)) -
        (if p ∣ N E then (0 : ℤ) else (p : ℤ)) * E.model.LFunction (p ^ k) := by
  obtain ⟨_, g, hχ, hq, _⟩ := h E
  have hpow (i : ℕ) := hq (p ^ i) (pow_ne_zero i hp.ne_zero)
  by_cases hN : p ∣ N E
  · have hc := (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul 2 hp hN _).mp
      (g.heckeUCuspNat_eq_qExpansion_coeff_smul hp hN) (p ^ (k + 1))
    rw [← pow_succ', hpow, hq p hp.ne_zero, hpow] at hc
    rw [ite_eq_left hN, zero_mul, sub_zero]
    exact_mod_cast hc
  · have hc := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp
      (hp.coprime_iff_not_dvd.mpr hN) g.mem_charSpace _).mp
        (g.heckeTCuspNat_eq_qExpansion_coeff_smul hp) (p ^ (k + 1))
    have hd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero _)
    have he : p ^ (k + 1) / p = p ^ k := by rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    rw [← pow_succ', ite_eq_left hd, he, hχ, MonoidHom.one_apply, Units.val_one, one_mul,
      show (2 : ℤ) - 1 = 1 by decide, zpow_one, hpow, hq p hp.ne_zero, hpow, hpow] at hc
    rw [ite_eq_right hN]
    exact_mod_cast hc

end ClassicalModularity

#print axioms ClassicalModularity.modular
#print axioms ClassicalModularity.recurrence

end PrimeTwists
