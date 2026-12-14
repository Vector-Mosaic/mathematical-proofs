import ECMassBase
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular

/-!
# An upper bound on the number of supersingular Legendre parameters

In the formal coordinate Z = −x/y, the denominator D of the invariant
differential satisfies D² = 1 + 2(1+t)Z² + (1−t)²Z⁴. In characteristic
p we have D^p ≡ 1 modulo Z^p. Thus the Hasse invariant is the coefficient
of Z^(p−1) in the ((p−1)/2)-th power of this quartic. Each pair of powers
of Z costs at most one degree in t. At t = 0 the coefficient is a unit.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti PowerSeries
open scoped Classical

variable {K : Type} [Field K]

private abbrev denom (t : K) := (Leg t).formalInvariantDifferentialDenom
private abbrev series (t : K) := (Leg t).formalGroup.invariantDifferential

/-- Eliminate the second formal coordinate using its quadratic equation. -/
private theorem denom_sq (t : K) :
    (denom t)^2 = 1 + C (2 * (1 + t)) * X^2 + C ((1 - t)^2) * X^4 := by
  have hw := (Leg t).formalW_wEquation
  rw [WeierstrassCurve.wEquationRHS_powerSeries] at hw
  rw [denom, WeierstrassCurve.formalInvariantDifferentialDenom_def]
  simp only [Leg, freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆,
    PowerSeries.smul_eq_C_mul, map_zero, map_one, map_ofNat, map_add, map_sub, map_mul,
    map_neg, map_pow] at hw ⊢
  linear_combination -4 * C t * X * hw

/-- At the nodal specialization the differential is the inverse of 1 + Z². -/
private theorem series_zero (k : ℕ) :
    coeff (2 * k) (series (0 : K)) = (-1 : K)^k := by
  have h : series (0 : K) * (1 + X^2) = 1 := by
    simpa [series, Leg, WeierstrassCurve.formalInvariantDifferentialDenom_def] using
      (Leg (0 : K)).invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hc := congrArg (coeff (2*k+2)) h
    rw [mul_add, mul_one, map_add, coeff_mul_X_pow, coeff_one, ite_eq_right (by omega), ih] at hc
    rw [Nat.mul_succ, pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_left hc

/-- Frobenius turns inversion into an ordinary power through degree p−1. -/
private theorem series_coeff (t : K) (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    coeff (p-1) (series t) = coeff (p-1) (denom t ^ (p-1)) := by
  have : CharP (PowerSeries K) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hd : X ∣ 1 - denom t := X_dvd_iff.mpr (by simp [denom])
  have hd' := pow_dvd_pow_of_dvd hd p
  rw [sub_pow_char, one_pow] at hd'
  have hmul : series t * denom t = 1 :=
    (Leg t).invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom
  have he : series t - denom t ^ (p-1) = series t * (1 - denom t ^ p) := by
    have hpow : denom t ^ p = denom t * denom t ^ (p-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    rw [mul_sub, mul_one, hpow, ← mul_assoc, hmul, one_mul]
  rw [← sub_eq_zero, ← map_sub, he]
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd' _) _ (Nat.sub_lt hp.out.pos one_pos)

/-- Coefficients of powers of the quartic vary polynomially with the parameter.
The weight bound applies even when n is below one of the two shifts. -/
private theorem coeff_polynomial (K : Type) [Field K] (k n : ℕ) :
    ∃ f : Polynomial K, f.natDegree ≤ n / 2 ∧
      ∀ t : K, f.eval t = coeff n (denom t ^ (2 * k)) := by
  induction k generalizing n with
  | zero =>
    refine ⟨Polynomial.C (coeff n (1 : PowerSeries K)), ?_, ?_⟩
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le _
    · simp only [Nat.mul_zero, pow_zero, Polynomial.eval_C, forall_const]
  | succ k ih =>
    obtain ⟨f, hf, ef⟩ := ih n
    obtain ⟨g, hg, eg⟩ := ih (n - 2)
    obtain ⟨h, hh, eh⟩ := ih (n - 4)
    let a : Polynomial K := Polynomial.C 2 * (1 + Polynomial.X)
    let b : Polynomial K := (1 - Polynomial.X)^2
    have ha : a.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp))
    have hb : b.natDegree ≤ 2 := by
      have hu : (1 - Polynomial.X : Polynomial K).natDegree ≤ 1 := by
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact Polynomial.natDegree_pow_le_of_le 2 hu
    refine ⟨f + (if 2 ≤ n then a * g else 0) + (if 4 ≤ n then b * h else 0), ?_, ?_⟩
    · refine Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le hf ?_) ?_
      · split
        · exact (Polynomial.natDegree_mul_le_of_le ha hg).trans (by omega)
        · simp
      · split
        · exact (Polynomial.natDegree_mul_le_of_le hb hh).trans (by omega)
        · simp
    · intro t
      rw [Nat.mul_succ, pow_add, mul_comm _ (denom t ^ 2), denom_sq,
        add_mul, add_mul, one_mul, mul_assoc (C _) (X ^ 2), mul_assoc (C _) (X ^ 4),
        map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
      split_ifs <;> simp [a, b, ef, eg, eh]

/-- Supersingular Legendre parameters lie among the roots of a nonzero
polynomial of degree at most (p−1)/2. -/
theorem target_bound (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [hp' : Fact p.Prime]
    [CharP K p] (hp : 3 < p) :
    Finite (Targets K p) ∧ 2 * Nat.card (Targets K p) ≤ p - 1 := by
  obtain ⟨k, hk⟩ := hp'.out.odd_of_ne_two (by omega)
  have hpk : p - 1 = 2 * k := by omega
  obtain ⟨f, hdeg, he⟩ := coeff_polynomial K k (p - 1)
  have eval (t : K) : f.eval t = coeff (p-1) (series t) := by
    rw [he, series_coeff t p, hpk]
  have hf : f ≠ 0 := by
    have h := eval 0
    rw [hpk, series_zero] at h
    intro hzero
    rw [hzero, Polynomial.eval_zero] at h
    exact (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) h.symm
  have root (t : Targets K p) : t.val ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def, eval]
    exact (Leg t.val).isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero.mp
      t.property.2
  let j : Targets K p → ↥f.roots.toFinset := fun t => ⟨t.val, root t⟩
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥f.roots.toFinset => x.val) h)
  refine ⟨Finite.of_injective j hj, ?_⟩
  have hcard := Nat.card_le_card_of_injective j hj
  rw [Nat.card_eq_fintype_card (α := ↥f.roots.toFinset), Fintype.card_coe] at hcard
  have hle := hcard.trans (f.roots.toFinset_card_le.trans f.card_roots')
  omega

#print axioms target_bound

end PrimeTwists.Elliptic.Mass
