import CovolumeArea
import Comparison
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Group factors in the sieve

We keep the Jacobian, kernel of doubling and group factors separate through
the local computations. `q = 0` denotes the unrestricted product. At a split
witness q the strict product uses the zero class, one of four.
-/
noncomputable section
open MeasureTheory Matrix Finset
open scoped ENNReal Modular MatrixGroups
namespace TwoMarked.Covolume

/-- Iwasawa coordinates on SL₂. The modular domain supplies the base.
An angular interval of length π accounts for the central sign. -/
def domain : Set (UpperHalfPlane × ℝ) := 𝒟 ×ˢ Set.Ico 0 Real.pi

def chartMeasure : Measure (UpperHalfPlane × ℝ) := ENNReal.ofReal (1/2) • volume

theorem chart_mass : chartMeasure domain = ENNReal.ofReal (Real.pi^2 / 6) := by
  rw [domain, chartMeasure, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_prod, area_closed, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def groupReal : ℝ := (chartMeasure.real domain)^4

theorem groupReal_eq : groupReal = (Real.pi^2 / 6)^4 := by
  rw [groupReal, Measure.real, chart_mass, ENNReal.toReal_ofReal (by positivity)]

/-- A 3-dimensional smooth group has measure 1/p³ per residue ball in
integral tangent coordinates. Here the scalar-free coordinates change the
four-factor Lie determinant by 8, including at the dyadic place. -/
def groupLocal (p : ℕ) : ℝ :=
  ((Nat.card SL(2, ZMod p) : ℝ) / (p : ℝ)^3)^4 / (padicNorm p 8 : ℝ)

theorem sl2_count {p : ℕ} (hp : p.Prime) :
    Nat.card SL(2, ZMod p) = p*(p^2-1) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [card_SL_field, ZMod.card, Fin.prod_univ_two]
  norm_num
  apply (Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt))
  have h' : p^2 - p = p * (p - 1) := by rw [sq, Nat.mul_sub, mul_one]
  rw [h']
  ring

theorem sl2_mass {p : ℕ} (hp : p.Prime) :
    (Nat.card SL(2, ZMod p) : ℝ) / (p : ℝ)^3 = 1 - 1 / (p : ℝ)^2 := by
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  rw [sl2_count hp, Nat.cast_mul, Nat.cast_sub hb, Nat.cast_one, Nat.cast_pow]
  field_simp

theorem groupLocal_eq {p : ℕ} (hp : p.Prime) :
    groupLocal p = Comparison.g p / (padicNorm p 8 : ℝ) := by
  rw [groupLocal, sl2_mass hp, Comparison.g]

def factorReal : ℝ := |(48 : ℝ)*4^8| * groupReal / 2

def factorLocal (q p : ℕ) : ℝ :=
  (padicNorm p (48*4^8) : ℝ) * groupLocal p / (padicNorm p 2 : ℝ) /
    (if p=q then 4 else 1)

def primeNorm (p a : ℕ) : ℝ := (padicNorm p a : ℝ)

theorem primeNorm_eq {p a : ℕ} (hp : p.Prime) (ha : a.Prime) :
    primeNorm p a = if p=a then (a:ℝ)⁻¹ else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact a.Prime := ⟨ha⟩
  rw [primeNorm]
  split
  · subst a
    rw [padicNorm.padicNorm_p hp.one_lt, Rat.cast_inv, Rat.cast_natCast]
  · rename_i h
    rw [padicNorm.padicNorm_of_prime_of_ne h, Rat.cast_one]

theorem padic_pow {p : ℕ} (hp : p.Prime) (x : ℚ) (n : ℕ) :
    padicNorm p (x^n) = (padicNorm p x)^n := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => rw [pow_zero, pow_zero, padicNorm.one]
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem factorLocal_eq (q : ℕ) {p : ℕ} (hp : p.Prime) :
    factorLocal q p = primeNorm p 3 * primeNorm p 2 ^ 16 * Comparison.g p /
      (if p=q then 4 else 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (padicNorm p 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (padicNorm.ne_zero (by norm_num))
  rw [factorLocal, groupLocal_eq hp, show (48:ℚ)*4^8 = 3*2^20 by norm_num,
    show (8:ℚ) = 2^3 by norm_num, padicNorm.mul, padic_pow hp, padic_pow hp, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_pow, primeNorm, primeNorm, Nat.cast_ofNat, Nat.cast_ofNat]
  congr 1
  field_simp

theorem unramified {q p : ℕ} (hp : p.Prime) (h : 3 < p) (hne : p ≠ q) :
    factorLocal q p = Comparison.g p := by
  rw [factorLocal_eq q hp, primeNorm_eq hp Nat.prime_three, primeNorm_eq hp Nat.prime_two,
    ite_eq_right hne, ite_eq_right (show p ≠ 3 by omega), ite_eq_right (show p ≠ 2 by omega)]
  simp

theorem prod_primeNorm {P a : ℕ} (ha : a.Prime) (hle : a ≤ P) :
    ∏ p ∈ (P+1).primesBelow, primeNorm p a = (a:ℝ)⁻¹ := by
  rw [prod_eq_single_of_mem a (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle,ha⟩)
    (fun p hp hne => by rw [primeNorm_eq (Nat.mem_primesBelow.mp hp).2 ha, ite_eq_right hne])]
  rw [primeNorm_eq ha ha, ite_eq_left rfl]

theorem raw_product {P q : ℕ} (hP : 3 ≤ P) :
    factorReal * ∏ p ∈ (P+1).primesBelow, factorLocal q p =
      4 * Comparison.volume P / ∏ p ∈ (P+1).primesBelow, (if p=q then (4:ℝ) else 1) := by
  rw [prod_congr rfl (s₁ := (P+1).primesBelow)
    (fun _ h => factorLocal_eq q (Nat.mem_primesBelow.mp h).2)]
  rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow,
    prod_primeNorm Nat.prime_three hP, prod_primeNorm Nat.prime_two (by omega),
    factorReal, groupReal_eq, Comparison.volume, abs_of_pos (by positivity)]
  ring

theorem strict_product {P q : ℕ} (hP : 3 ≤ P) (hq : q.Prime) (hle : q ≤ P) :
    factorReal * ∏ p ∈ (P+1).primesBelow, factorLocal q p = Comparison.volume P := by
  rw [raw_product hP, prod_eq_single_of_mem q (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle,hq⟩)
    (fun _ _ hne => ite_eq_right hne), ite_eq_left rfl]
  ring

theorem full_product {P : ℕ} (hP : 3 ≤ P) :
    factorReal * ∏ p ∈ (P+1).primesBelow, factorLocal 0 p = 4 * Comparison.volume P := by
  rw [raw_product hP, prod_eq_one (fun _ h => ite_eq_right (Nat.mem_primesBelow.mp h).2.ne_zero),
    div_one]

end TwoMarked.Covolume

#print axioms TwoMarked.Covolume.strict_product
#print axioms TwoMarked.Covolume.full_product
