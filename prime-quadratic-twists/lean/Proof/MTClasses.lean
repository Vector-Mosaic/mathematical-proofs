import MCMajor
import MLPeriodic

/-!
# Disjoint residue classes of a Dirichlet convolution

Group the correction coefficient by its index modulo the period. Each
class then multiplies an ordinary periodic L-series. The disjoint classes
partition the summable majorant, so summing them costs no extra period.
-/

noncomputable section
namespace PrimeTwists.Moment
open Filter
open scoped Classical Topology

namespace PeriodicSF


variable {r : ℕ} {b : ℕ → ℝ} {E : ShortCurve}

def sel {α : Type} [Zero α] (j : ZMod r) (x : ℕ → α) (d : ℕ) : α :=
  if (d : ZMod r) = j then x d else 0

def piece (E : ShortCurve) (j : ZMod r) (t : ℂ) : ℂ :=
  ∑' d, LSeries.term (sel j (c E t)) (3/2+t) d

def Majorizes (E : ShortCurve) (b : ℕ → ℝ) : Prop :=
  ∀ t : ℂ, -(1/8) ≤ t.re → ∀ n : ℕ, ‖c E t n‖ / (n:ℝ)^(11/8:ℝ) ≤ b n

theorem Majorizes.nonneg (hb : Majorizes E b) (d : ℕ) : 0 ≤ b d :=
  le_trans (by positivity) (hb 0 (by norm_num) d)

theorem Majorizes.summable (hb : Majorizes E b) (hs : Summable b) (j : ZMod r) :
    Summable (sel j b) := by
  refine hs.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
  · unfold sel
    split
    exacts [hb.nonneg d, le_rfl]
  · unfold sel
    split
    exacts [le_rfl, hb.nonneg d]

theorem sum_sel [NeZero r] (hb : Majorizes E b) (hs : Summable b) :
    ∑ j : ZMod r, ∑' d, sel j b d = ∑' d, b d := by
  rw [← Summable.tsum_finsetSum (f := fun j : ZMod r => sel j b)
    (fun j _ => hb.summable hs j)]
  exact tsum_congr fun d => by simp [sel]

variable (j : ZMod r) {t : ℂ}

theorem estimate (hb : Majorizes E b) (ht : -1/8 < t.re) (d : ℕ) :
    ‖LSeries.term (sel j (c E t)) (3/2+t) d‖ ≤ sel j b d := by
  have ht' : -(1/8) ≤ t.re := by linarith
  rcases eq_or_ne d 0 with rfl | hd
  · rw [LSeries.term_zero, norm_zero]
    unfold sel
    split
    exacts [hb.nonneg _, le_rfl]
  rw [LSeries.term_of_ne_zero hd]
  unfold sel
  split
  · have hexp : 11/8 ≤ (3/2+t).re := by norm_num; linarith
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    rw [norm_div, Complex.norm_natCast_cpow_of_re_ne_zero d
      (by linarith : (3/2+t).re ≠ 0)]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hd1 hexp)).trans (hb t ht' d)
  · simp

theorem piece_hasSum (hb : Majorizes E b) (hs : Summable b) (ht : -1/8 < t.re) :
    LSeriesHasSum (sel j (c E t)) (3/2+t) (piece E j t) :=
  (Summable.of_norm_bounded (hb.summable hs j) (estimate j hb ht)).hasSum

theorem piece_norm (hb : Majorizes E b) (hs : Summable b) (ht : -1/8 < t.re) :
    ‖piece E j t‖ ≤ ∑' d, sel j b d :=
  HasSum.norm_le_of_bounded (piece_hasSum j hb hs ht)
    (hb.summable hs j).hasSum (estimate j hb ht)

theorem piece_analytic (hb : Majorizes E b) (hs : Summable b) :
    AnalyticOnNhd ℂ (piece E j) {t | -1/8 < t.re} := by
  have ho : IsOpen {t : ℂ | -1/8 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun d z => LSeries.term (sel j (c E z)) (3/2+z) d)
    (hb.summable hs j) ?_ ho (fun d z hz => estimate j hb hz d)).analyticOnNhd ho
  intro d z hz
  change -1/8 < z.re at hz
  apply DifferentiableAt.differentiableWithinAt
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [LSeries.term_zero]
    exact differentiableAt_const _
  simp only [LSeries.term_of_ne_zero hd, div_eq_mul_inv, ← Complex.cpow_neg]
  have ha : DifferentiableAt ℂ (fun z : ℂ => -(3/2+z)) z := by fun_prop
  refine DifferentiableAt.mul ?_ (ha.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hd)))
  by_cases h : (d : ZMod r) = j
  · simp only [sel, ite_eq_left h]
    exact (analytic_c E d (by linarith : -(1/8) ≤ z.re)).differentiableAt
  · simp only [sel, ite_eq_right h]
    exact differentiableAt_const _

theorem dilate {h : ℕ → ℂ} (hh : Function.Periodic h r) (a : ℕ) :
    Function.Periodic (fun n => h (a * n)) r := by
  intro n
  simpa [mul_add] using hh.nat_mul a (a * n)

theorem dilate_mod {h : ℕ → ℂ} (hh : Function.Periodic h r) (d k : ℕ) :
    h ((d : ZMod r).val * k) = h (d * k) := by
  rw [ZMod.val_natCast, Nat.mul_comm _ k, Nat.mul_comm d k]
  exact (dilate hh k).map_mod_nat d

#print axioms piece_analytic
#print axioms sum_sel


/-- In each divisor pair the first divisor selects exactly one class. -/
theorem classes_convolution [NeZero r] (E : ShortCurve) (t : ℂ)
    {h : ℕ → ℂ} (hh : Function.Periodic h r) (n : ℕ) :
    (∑ j : ZMod r, LSeries.convolution (sel j (c E t))
      (fun k => coeffE E k * h (j.val * k)) n) =
      (if Squarefree n then modified E t n else 0) * h n := by
  rw [convolve, Finset.sum_mul]
  simp only [LSeries.convolution_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab hab => ?_
  simp only [sel, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [dilate_mod hh, (Nat.mem_divisorsAntidiagonal.mp hab).1, mul_assoc]

#print axioms classes_convolution

end PeriodicSF
end PrimeTwists.Moment
