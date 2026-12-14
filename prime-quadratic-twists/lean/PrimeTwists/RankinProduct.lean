module

public import PrimeTwists.RankinLocal
public import PrimeTwists.RankinNewform
public import PrimeTwists.TwistCoefficientsConductor
public import PrimeTwists.CMInput
public import Mathlib.NumberTheory.LSeries.Convolution
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

@[expose] public section

/-!
# The actual product of the two twisted Dirichlet series

The hypothesis on the level here is splitting, not a restriction on its
prime exponents. It ensures that both coefficient identities hold at all
indices, including prime powers at primes dividing the conductor.
-/

noncomputable section
namespace PrimeTwists.Rankin

open TauCeti ArithmeticFunction
open scoped WeierstrassCurve

variable {N : ℕ} {D d : ℤ} (h : HeegnerPair N D d)

include h in
theorem discriminant : Squarefree (D*d) ∧ D*d % 4 = 1 := by
  refine ⟨Int.squarefree_natAbs.mp ?_, ?_⟩
  · rw [Int.natAbs_mul]
    exact (Nat.squarefree_mul h.cop).mpr
      ⟨Int.squarefree_natAbs.mpr h.fixed, Int.squarefree_natAbs.mpr h.varying⟩
  · exact (h.modD.mul h.modd).eq.trans (by decide)

include h in
theorem exists_field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ NumberField.discr K = D*d := by
  have : Fact (¬ IsSquare (D*d)) := ⟨fun hs =>
    (not_lt_of_ge hs.nonneg) (h.imag.trans (by decide))⟩
  let K := QuadraticAlgebra ℚ ((D*d : ℤ) : ℚ) 0
  exact ⟨K, inferInstance, inferInstance, QuadraticAlgebra.finrank_eq_two _ _,
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (discriminant h).1 (discriminant h).2⟩

include h in
theorem coprime (hN : N ≠ 0) : D.natAbs.Coprime N ∧ d.natAbs.Coprime N := by
  rw [← Nat.coprime_mul_iff_left, ← Int.natAbs_mul]
  refine Nat.coprime_of_dvd ?_
  intro p hp hpd hpn
  let : Fact p.Prime := ⟨hp⟩
  have he := h.split.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hN⟩) hp
  have hz : legendreSym p (D*d) = 0 := (legendreSym.eq_zero_iff p _).mpr (by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (D*d) p).mpr (Int.natCast_dvd.mpr hpd))
  rw [hz, legendreSym.at_one] at he
  contradiction

/-- The product of the two primitive elliptic series, in arithmetic normalization. -/
def product (B : ShortCurve) (D d : ℤ) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    ArithmeticFunction ℤ :=
  (B.twist D hD).model.LFunction * (B.twist d hd).model.LFunction

theorem product_mult (B : ShortCurve) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (product B D d hD hd).IsMultiplicative :=
  (WeierstrassCurve.isMultiplicative_LFunction _).mul
    (WeierstrassCurve.isMultiplicative_LFunction _)

theorem product_prime_power (B : ShortCurve) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    (hc : D.natAbs.Coprime (Ideal.absNorm (B.model.algorithmicConductor ℤ)) ∧
      d.natAbs.Coprime (Ideal.absNorm (B.model.algorithmicConductor ℤ)))
    (H : HeegnerPair N D d) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    product B D d hD hd (p^k) =
      pair (fun i => B.model.LFunction (p^i)) (kroneckerSym D p) (kroneckerSym d p) k := by
  rw [product, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => (B.twist D hD).model.LFunction a * (B.twist d hd).model.LFunction b),
    Nat.sum_divisors_prime_pow hp, pair]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos,
    B.twist_LFunction_of_coprime hD H.fixed H.modD hc.1,
    B.twist_LFunction_of_coprime hd H.varying H.modd hc.2,
    Nat.cast_pow, Nat.cast_pow, kroneckerSym_pow_right, kroneckerSym_pow_right]

/-- Entire continuation of a Dirichlet series with integral coefficients. -/
def Series (a : ArithmeticFunction ℤ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Set.univ ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    LSeriesHasSum (fun n => (a n : ℂ)) s (f s)

open scoped Topology in
theorem Series.unique {a : ArithmeticFunction ℤ} {f g : ℂ → ℂ}
    (hf : Series a f) (hg : Series a g) : f = g := by
  obtain ⟨σ,hσ⟩ := hf.2
  obtain ⟨τ,hτ⟩ := hg.2
  let z : ℂ := ↑(max σ τ + 1)
  have hz : max σ τ < z.re := by simp [z]
  apply hf.1.eq_of_eventuallyEq hg.1 (z₀ := z)
  have hU : {s : ℂ | max σ τ < s.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  filter_upwards [hU] with s hs
  exact (hσ s ((le_max_left σ τ).trans_lt hs)).unique (hτ s ((le_max_right σ τ).trans_lt hs))

theorem product_series (B : ShortCurve) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    (L : ShortCurve → ℂ → ℂ) (hL : ∀ E, Continues E (L E)) :
    Series (product B D d hD hd)
      (fun s => L (B.twist D hD) s * L (B.twist d hd) s) := by
  obtain ⟨hf,σ,hs⟩ := hL (B.twist D hD)
  obtain ⟨hg,τ,ht⟩ := hL (B.twist d hd)
  refine ⟨hf.mul hg, max σ τ, ?_⟩
  intro s hst
  have h' := (hs s ((le_max_left σ τ).trans_lt hst)).convolution
    (ht s ((le_max_right σ τ).trans_lt hst))
  rw [LSeries.convolution_def] at h'
  have e : (fun n => (product B D d hD hd n : ℂ)) = fun n =>
      ∑ a ∈ n.divisorsAntidiagonal, ((B.twist D hD).model.LFunction a.1 : ℂ) *
        ((B.twist d hd).model.LFunction a.2 : ℂ) := by
    funext n
    simp only [product, ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul]
  rw [e]
  exact h'

#print axioms discriminant
#print axioms exists_field
#print axioms coprime
#print axioms product_mult
#print axioms product_prime_power
#print axioms Series.unique
#print axioms product_series

end PrimeTwists.Rankin
