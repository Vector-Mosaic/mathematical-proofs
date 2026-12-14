module

public import PrimeTwists.RankinProduct
public import PrimeTwists.RankinGenus
public import PrimeTwists.RankinCorrection

@[expose] public section

/-!
# Euler identity for the genus Rankin series

The ideal-count series is multiplied by the square-supported Dirichlet
factor with coefficient p χ_D(p) χ_d(p) at p² away from the level.
The proof works in integral arithmetic functions at all primes and at
all powers. The analytic continuation is then determined by uniqueness.
-/

noncomputable section
namespace PrimeTwists.Rankin
open TauCeti ArithmeticFunction
open scoped WeierstrassCurve

variable (B : ShortCurve) (K : Type) [Field K] [NumberField K] (D d : ℤ)

/-- Pointwise product of elliptic coefficients with weighted ideal counts. -/
def core : ArithmeticFunction ℤ :=
  ⟨fun n => B.model.LFunction n * genusNumber K D d n, by simp⟩

theorem core_apply (n : ℕ) :
    core B K D d n = B.model.LFunction n * genusNumber K D d n := rfl

theorem core_mult : (core B K D d).IsMultiplicative := by
  have hb := WeierstrassCurve.isMultiplicative_LFunction B.model
  constructor
  · rw [core_apply, hb.map_one, genusNumber_one, one_mul]
  intro n m hc
  by_cases hn : n = 0
  · simp [hn]
  by_cases hm : m = 0
  · simp [hm]
  rw [core_apply, core_apply, core_apply, hb.map_mul_of_coprime hc,
    genusNumber_mul K D d hn hm hc]
  ring

def correction (N : ℕ) (D d : ℤ) (p : ℕ) : ℤ :=
  (if p ∣ N then (0 : ℤ) else (p : ℤ)) * kroneckerSym D p * kroneckerSym d p

/-- Coefficients of the classical Rankin series, in weight two. -/
def coefficients (N : ℕ) : ArithmeticFunction ℤ :=
  squareCorr (correction N D d) * core B K D d

variable {B K D d} {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}

/-- Product identity including the factors at bad primes and at two. -/
theorem factorization (h : ClassicalModularity N w) (B : ShortCurve)
    (hN : N B = Ideal.absNorm (B.model.algorithmicConductor ℤ))
    (H : HeegnerPair (N B) D d) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hΔ : NumberField.discr K = D * d) :
    coefficients B K D d (N B) = product B D d hD hd := by
  have hh := (squareCorr_mult (correction (N B) D d)).mul (core_mult B K D d)
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ hh _ (product_mult B hD hd)).mpr
  intro p k hp
  have hc := coprime H ((h B).choose.out)
  rw [hN] at hc
  rw [product_prime_power B hD hd hc H p hp k]
  let a := fun i : ℕ => B.model.LFunction (p ^ i)
  have h0 : a 0 = 1 := by
    simp [a]
  have hr : ∀ i, a (i + 2) = a 1 * a (i + 1) -
      (if p ∣ N B then (0 : ℤ) else (p : ℤ)) * a i := by
    simpa [a] using h.recurrence B p hp
  induction k using Nat.twoStepInduction with
  | zero => rw [pow_zero, pair_zero _ _ _ h0, hh.map_one]
  | one =>
    rw [pow_one, squareCorr_one _ _ p hp, core_apply, pair_one _ _ _ h0]
    have h1 := genusNumber_prime_pow K hK D d hΔ p hp 1
    rw [pow_one] at h1
    rw [h1]
    simp only [genus, a, pow_one]
  | more k hk _ =>
    rw [squareCorr_rec _ _ p hp k, core_apply, genusNumber_prime_pow K hK D d hΔ p hp,
      hk, pair_rec _ _ _ _ h0 hr]
    rfl

#print axioms core_mult
#print axioms factorization
end PrimeTwists.Rankin
