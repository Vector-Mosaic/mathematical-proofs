import MDNumerator
import MPDiagonal

/-!
# summing over the square part of the twisting index

To remove a prime from the inner series one multiplies by its denominator
and divides by its corrected numerator. The product converges absolutely
on the initial domain of comparison.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) (M b : ℕ) {p r : ℕ} {z t : ℂ}

def ratio (b p : ℕ) (z t : ℂ) : ℂ :=
  twistDenom E b p z / numerator E b p z t

def radicalRatio (b r : ℕ) (z t : ℂ) : ℂ :=
  ∏ p ∈ r.primeFactors, ratio E b p z t

def rPart (z t : ℂ) (r : ℕ) : ℂ :=
  if r.Coprime M ∧ r ≠ 0 then radicalRatio E b r z t * (r:ℂ)^(-(2+2*t-2*z)) else 0

theorem ratio_prod (hr : r ≠ 0) (z t : ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∣ r then ratio E b p.val z t else 1)
      (radicalRatio E b r z t) := by
  let s := r.primeFactors.subtype Nat.Prime
  have hmem (p : Nat.Primes) : p ∈ s ↔ p.val ∣ r := by
    change (⟨p.val,p.property⟩ : {p : ℕ // Nat.Prime p}) ∈ r.primeFactors.subtype Nat.Prime ↔ _
    rw [Finset.mem_subtype, Nat.mem_primeFactors]
    exact ⟨fun h => h.2.1, fun h => ⟨p.property,h,hr⟩⟩
  have h := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := s)
    (f := fun p : Nat.Primes => if p.val ∣ r then ratio E b p.val z t else 1)
    (fun p hp => ite_eq_right (mt (hmem p).mpr hp))
  have he : (∏ p ∈ s, if p.val ∣ r then ratio E b p.val z t else 1) =
      radicalRatio E b r z t := by
    refine (Finset.prod_congr rfl (g := fun p : Nat.Primes => ratio E b p.val z t)
      (fun p hp => ite_eq_left ((hmem p).mp hp))).trans ?_
    exact Finset.prod_subtype_of_mem (fun p => ratio E b p z t)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  exact he ▸ h

theorem ratio_bound (hp : p.Prime) (hz : 10 < z.re) (ht : 70 < t.re) :
    ‖ratio E b p z t‖ ≤ (p:ℝ)^2 := by
  have hd := twistDenom_close E b hp hz
  have hn := numerator_large E b hp hz ht
  have hl := norm_sub_norm_le (twistDenom E b p z) (1:ℂ)
  rw [norm_one, norm_sub_rev] at hl
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (4:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  rw [ratio, norm_div, div_le_iff₀ (by linarith : 0 < ‖numerator E b p z t‖)]
  nlinarith only [hd, hl, mul_le_mul h2 hn (by norm_num) (by positivity)]

theorem radicalRatio_bound (hr : r ≠ 0) (hz : 10 < z.re) (ht : 70 < t.re) :
    ‖radicalRatio E b r z t‖ ≤ (r:ℝ)^2 := by
  rw [radicalRatio, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ hp => ratio_bound E b (Nat.prime_of_mem_primeFactors hp) hz ht)).trans
  rw [Finset.prod_pow, ← Nat.cast_prod]
  gcongr
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Nat.prod_primeFactors_dvd r)

theorem rPart_summable (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    Summable (fun r : ℕ => ‖rPart E M b z t r‖) := by
  refine Summable.of_nonneg_of_le (fun r => norm_nonneg _)
    (f := fun n : ℕ => (n:ℝ)^(-(2:ℝ))) ?_ (Real.summable_nat_rpow.mpr (by norm_num))
  intro r
  rw [rPart]
  split
  · next h =>
    have hr : 0 < r := Nat.pos_of_ne_zero h.2
    have hp : (0:ℝ) < r := by positivity
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hr]
    have hb := radicalRatio_bound E b h.2 hz ht
    refine le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
    norm_num [Complex.mul_re]
    linarith
  · simp only [norm_zero]; positivity

theorem rPart_mul {a c : ℕ} (hc : a.Coprime c) :
    rPart E M b z t (a*c) = rPart E M b z t a * rPart E M b z t c := by
  by_cases ha : a.Coprime M ∧ a ≠ 0
  · by_cases hd : c.Coprime M ∧ c ≠ 0
    · have hh : (a*c).Coprime M ∧ a*c ≠ 0 := ⟨Nat.coprime_mul_iff_left.mpr ⟨ha.1, hd.1⟩, mul_ne_zero ha.2 hd.2⟩
      simp only [rPart, ite_eq_left ha, ite_eq_left hd,
        ite_eq_left hh,
        radicalRatio, Nat.primeFactors_mul ha.2 hd.2, Finset.prod_union hc.disjoint_primeFactors,
        moment_nat_mul_cpow]
      ring
    · have h : ¬ (a*c).Coprime M ∨ a*c = 0 := by
        simp only [Nat.coprime_mul_iff_left, mul_eq_zero]
        tauto
      simp only [rPart, ite_eq_right hd, ite_eq_right (show ¬ ((a*c).Coprime M ∧ a*c ≠ 0) by tauto), mul_zero]
  · have h : ¬ (a*c).Coprime M ∨ a*c = 0 := by
      simp only [Nat.coprime_mul_iff_left, mul_eq_zero]
      tauto
    simp only [rPart, ite_eq_right ha, ite_eq_right (show ¬ ((a*c).Coprime M ∧ a*c ≠ 0) by tauto), zero_mul]

end PrimeTwists.Moment
