import GlueCRT

/-! # Finite support of denominators and determinant normalization -/

open Finset Filter
noncomputable section
namespace TwoMarked.Glue

theorem norm_int_iff (z : ℤ) (p : Nat.Primes) :
    ‖(z : Local p)‖ = 1 ↔ p.val.Coprime z.natAbs := by
  rw [Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one,
    Nat.coprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]

theorem int_of_all_integral (r : ℚ) (h : ∀ p : Nat.Primes, ‖(r : Local p)‖ ≤ 1) :
    (r.num : ℚ) = r := by
  apply (Rat.den_eq_one_iff r).mp
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  let : Fact p.Prime := ⟨hp⟩
  let q : Nat.Primes := ⟨p,hp⟩
  have hn : ‖(r.num : Local q)‖ = 1 := (norm_int_iff _ _).mpr
    (r.reduced.symm.of_dvd_left hd)
  have hd' : ‖(r.den : Local q)‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hd
  have h0 : (r.den : Local q) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hh := h q
  rw [Rat.cast_def, norm_div, hn, div_le_iff₀ (norm_pos_iff.mpr h0),one_mul] at hh
  exact (not_lt_of_ge hh) hd'

theorem eventually_coprime {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, p.val.Coprime n := by
  have nt : Function.Injective (fun p : Nat.Primes => p.val) :=
    fun _ _ h => Subtype.ext h
  filter_upwards [nt.tendsto_cofinite.eventually n.primeFactors.eventually_cofinite_notMem]
    with p hp
  exact p.property.coprime_iff_not_dvd.mpr fun h =>
    hp (Nat.mem_primeFactors.mpr ⟨p.property,h,hn⟩)

theorem eventually_unit {r : ℚ} (hr : r ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(r : Local p)‖ = 1 := by
  filter_upwards [eventually_coprime r.den_ne_zero,
    eventually_coprime (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr))] with p hd hn
  rw [Rat.cast_def, norm_div, (norm_int_iff _ _).mpr hn,
    Padic.norm_natCast_eq_one_iff.mpr hd, div_one]

theorem eventually_integral (r : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(r : Local p)‖ ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr]
  exact (eventually_unit hr).mono fun _ hp => hp.le

theorem four_scalars_prod (S : Finset Nat.Primes)
    (x : Fin 4 → (p : Nat.Primes) → Local p)
    (h : ∀ p ∈ S, ∏ i, x i p = 1) :
    ∏ i, scalar S (x i) = 1 := by
  unfold scalar
  rw [Finset.prod_comm]
  refine prod_eq_one fun p hp => ?_
  have hn (i : Fin 4) : x i p ≠ 0 :=
    (prod_ne_zero_iff.mp (by rw [h p hp]; exact one_ne_zero)) i (mem_univ _)
  have hn' : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have he : (∏ i, x i p).valuation = 0 := by rw [h p hp, Padic.valuation_one]
  rw [Fin.prod_univ_four, Padic.valuation_mul (mul_ne_zero (mul_ne_zero (hn _) (hn _))
    (hn _)) (hn _), Padic.valuation_mul (mul_ne_zero (hn _) (hn _)) (hn _),
    Padic.valuation_mul (hn _) (hn _)] at he
  rw [Fin.prod_univ_four, ← zpow_add₀ hn', ← zpow_add₀ hn', ← zpow_add₀ hn', he, zpow_zero]

end TwoMarked.Glue
