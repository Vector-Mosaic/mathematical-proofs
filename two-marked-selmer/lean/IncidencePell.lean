import IncidencePellReduce
import Mathlib.Algebra.Squarefree.Basic

/-!
# Uniform small-box bound for x² − Dy² = N

There is no sign restriction or nonsquare hypothesis on D. Moving its
square factor to y costs at most a quadratic increase of the coordinate
bound. The elementary dyadic gap then gives one logarithm times the
square of the divisor function of |N|.
-/

noncomputable section
namespace TwoMarked.Incidence.Pell
open Real Finset

lemma cast_natAbs (z : ℤ) : (z.natAbs : ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem levels {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ m : ℕ, 2*R^2 < (2:ℝ)^m ∧ (m:ℝ) ≤ C*R^ε := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2/(ε*log 2)+3, by positivity, fun R hR => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ)<2)
  refine ⟨1+(k+1)*2,?_,?_⟩
  · rw [pow_add,pow_one,pow_mul]
    gcongr
  have he : (k:ℝ) * (ε * log 2) ≤ R^ε := by
    calc
      _ = log (((2:ℝ)^k)^ε) := by rw [log_rpow (by positivity),log_pow]; ring
      _ ≤ ((2:ℝ)^k)^ε - 1 := log_le_sub_one_of_pos (by positivity)
      _ ≤ ((2:ℝ)^k)^ε := by linarith
      _ ≤ _ := rpow_le_rpow (by positivity) hk hε.le
  rw [add_mul _ (3:ℝ),div_mul_eq_mul_div]
  have hm : 2*(k:ℝ) ≤ 2*R^ε/(ε*log 2) := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  push_cast
  linarith [one_le_rpow hR hε.le]

private theorem boxed {D N : ℤ} {R : ℝ} (hR : 1 ≤ R)
    (hd : D ≠ 0) (hn : N ≠ 0) (hD : |(D:ℝ)| ≤ R)
    {m : ℕ} (hm : 2*R^2 < (2:ℝ)^m) (S : Finset (ℤ × ℤ))
    (hs : ∀ x ∈ S, |(x.1:ℝ)| ≤ R ∧ |(x.2:ℝ)| ≤ R ∧ x.1^2-D*x.2^2=N) :
    S.card ≤ 18*m*N.natAbs.divisors.card^2 := by
  obtain ⟨e,d,he,hsq⟩ := exists_sq_mul_squarefree D
  have he' := left_ne_zero_of_mul (he.trans_ne hd)
  have he0 : e ≠ 0 := fun hz => he' (by rw [hz]; norm_num)
  have hdiv : e ∣ D := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hle : |(e:ℝ)| ≤ R := by
    apply le_trans _ hD
    rw [← cast_natAbs, ← cast_natAbs]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natAbs_dvd_natAbs.mpr hdiv))
  let f (z : ℤ × ℤ) := (z.1,e*z.2)
  have hi : Function.Injective f := by
    intro x y heq
    simp only [f, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (mul_left_cancel₀ he0 heq.2)
  rw [← card_image_of_injective S hi]
  apply squarefree_bound (right_ne_zero_of_mul (he.trans_ne hd))
    (Int.squarefree_natAbs.mpr hsq) hn
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hu,hv,hxy⟩ := hs x hx
  simp only [f]
  constructor
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    simp only [size, Nat.cast_add,cast_natAbs,Int.cast_mul,abs_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply lt_of_le_of_lt _ hm
    have hmul := mul_le_mul hle hv (abs_nonneg _) (by linarith)
    nlinarith
  · rw [← he] at hxy
    linear_combination hxy

theorem count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ D N : ℤ, D ≠ 0 → N ≠ 0 →
      |(D:ℝ)| ≤ R → |(N:ℝ)| ≤ R → ∀ S : Finset (ℤ × ℤ),
      (∀ x ∈ S, |(x.1:ℝ)| ≤ R ∧ |(x.2:ℝ)| ≤ R ∧ x.1^2-D*x.2^2=N) →
      (S.card:ℝ) ≤ C*R^ε := by
  obtain ⟨A,hA,ha⟩ := levels (half_pos hε)
  obtain ⟨B,hB,hb⟩ := Packing.divisor_growth 2 (half_pos hε)
  refine ⟨18*A*B,by positivity,?_⟩
  intro R hR D N hd hn hD hN S hs
  have hr := zero_lt_one.trans_le hR
  obtain ⟨m,hm,hml⟩ := ha R hR
  have hτ : (N.natAbs.divisors.card:ℝ)^2 ≤ B * R^(ε/2) := by
    apply (hb _ (Int.natAbs_pos.mpr hn)).trans
    rw [cast_natAbs]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hN (half_pos hε).le) hB.le
  calc
    (S.card:ℝ) ≤ 18*m*(N.natAbs.divisors.card:ℝ)^2 := by
      exact_mod_cast boxed hR hd hn hD hm S hs
    _ ≤ 18*(A*R^(ε/2)) * (B*R^(ε/2)) := by gcongr
    _ = _ := by
      rw [show R^ε = R^(ε/2) * R^(ε/2) by rw [← rpow_add hr, add_halves]]
      ring

end TwoMarked.Incidence.Pell

#print axioms TwoMarked.Incidence.Pell.count

