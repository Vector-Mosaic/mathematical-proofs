import Mathlib

/-!
# Rational gluing without a lattice basis algorithm

At each prime choose the p-primary part of the desired additive residue.
Their finite sum realizes the simultaneous congruences. Products of powers
of primes solve the multiplicative version with positive sign.
-/

open Finset
noncomputable section
namespace TwoMarked.Glue

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev Local (p : Nat.Primes) := ℚ_[p.val]

theorem norm_other_prime (p q : Nat.Primes) (hne : p ≠ q) :
    ‖(q.val : Local p)‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.property q.property).mpr
    fun h => hne (Subtype.ext h))

theorem primary (p : Nat.Primes) (x : Local p) :
    ∃ r : ℚ, ‖(r : Local p) - x‖ ≤ 1 ∧ ∀ q : Nat.Primes, q ≠ p → ‖(r : Local q)‖ ≤ 1 := by
  let n := (-x.valuation).toNat
  have hp : (p.val : Local p) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have h : ‖(p.val : Local p)^n * x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (pow_ne_zero n hp) hx,
      Padic.valuation_pow, Padic.valuation_p, mul_one]
    unfold n
    omega
  let y : ℤ_[p.val] := ⟨(p.val : Local p)^n * x,h⟩
  let b := y.appr n
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
  have he : (p.val : Local p)^n * x - b = (p.val : Local p)^n * w := by
    have hh := congrArg (fun t : ℤ_[p.val] => (t : Local p)) hw
    simpa only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] using hh
  refine ⟨(b : ℚ) / (p.val : ℚ)^n, ?_, ?_⟩
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast, norm_sub_rev]
    have eq : x - b / (p.val : Local p)^n = w := by
      rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff (pow_ne_zero n hp)]
      linear_combination he
    rw [eq]
    exact w.property
  · intro q hq
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast,
      norm_div, norm_pow, norm_other_prime q p hq, one_pow, div_one]
    simpa using Padic.norm_int_le_one (p := q.val) (b : ℤ)

theorem sum_integral {ι : Type} (p : Nat.Primes) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ‖(f i : Local p)‖ ≤ 1) : ‖(↑(∑ i ∈ s, f i) : Local p)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, Rat.cast_add]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h i (mem_insert_self i s)) (ih (fun j hj => h j (mem_insert_of_mem hj))))

/-- Simultaneous additive approximation, preserving integrality everywhere else. -/
theorem approximate (S : Finset Nat.Primes) (x : (p : Nat.Primes) → Local p) :
    ∃ r : ℚ, (∀ p ∈ S, ‖(r : Local p) - x p‖ ≤ 1) ∧
      ∀ p ∉ S, ‖(r : Local p)‖ ≤ 1 := by
  choose b hb hc using fun p => primary p (x p)
  refine ⟨∑ p ∈ S, b p, ?_, ?_⟩
  · intro p hp
    rw [← sum_erase_add _ _ hp, Rat.cast_add, add_sub_assoc]
    exact (Padic.nonarchimedean _ _).trans (max_le
      (sum_integral p _ b fun q hq => hc q p (mem_erase.mp hq).1.symm) (hb p))
  · intro p hp
    exact sum_integral p S b fun q hq => hc q p fun e => hp (e ▸ hq)

def scalar (S : Finset Nat.Primes) (x : (p : Nat.Primes) → Local p) : ℚ :=
  ∏ p ∈ S, (p.val : ℚ) ^ (x p).valuation

theorem scalar_pos (S : Finset Nat.Primes) (x : (p : Nat.Primes) → Local p) :
    0 < scalar S x := by
  apply prod_pos
  intro p _
  exact zpow_pos (by exact_mod_cast p.property.pos) _

theorem scalar_norm {S : Finset Nat.Primes} (x : (p : Nat.Primes) → Local p)
    {p : Nat.Primes} (hp : p ∈ S) (hx : x p ≠ 0) :
    ‖(scalar S x : Local p)‖ = ‖x p‖ := by
  rw [scalar, Rat.cast_prod, norm_prod, prod_eq_single_of_mem p hp]
  · rw [Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hx]
  · intro q _ hq
    rw [Rat.cast_zpow, Rat.cast_natCast, norm_zpow, norm_other_prime p q hq.symm, one_zpow]

theorem scalar_norm_out {S : Finset Nat.Primes} (x : (p : Nat.Primes) → Local p)
    {p : Nat.Primes} (hp : p ∉ S) : ‖(scalar S x : Local p)‖ = 1 := by
  rw [scalar, Rat.cast_prod, norm_prod]
  apply prod_eq_one
  intro q hq
  rw [Rat.cast_zpow, Rat.cast_natCast, norm_zpow,
    norm_other_prime p q (fun h => hp (h ▸ hq)), one_zpow]

end TwoMarked.Glue
