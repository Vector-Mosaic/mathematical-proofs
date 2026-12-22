import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the homogeneous duplication map

The integral numerator and denominator are compared in two norms. The
weighted norm controls points on the scale of the coefficients. Outside
that scale the numerator dominates. An elementary Bézout identity bounds
the loss at every later iterate. -/

noncomputable section
namespace TwoMarked.Repulsion

variable {R : Type*} [CommRing R]

/-- Homogeneous numerator of the short duplication map. -/
def num (A B u v : R) := u^4 - 2*A*u^2*v^2 - 8*B*u*v^3 + A^2*v^4

/-- Homogeneous denominator, including the factor of v at infinity. -/
def den (A B u v : R) := 4 * (u^3*v + A*u*v^3 + B*v^4)

/-- The short cubic discriminant, up to sign. -/
def disc (A B : R) := 4*A^3 + 27*B^2

lemma bezout (A B u v : R) :
    4 * disc A B * v^7 = 4*v*(3*u^2 + 4*A*v^2)*num A B u v +
      (-3*u^3 + 5*A*u*v^2 + 27*B*v^3)*den A B u v := by
  unfold disc num den
  ring

def mass (u v : ℝ) := max |u| |v|

variable {A B S u v : ℝ}

lemma weighted_step (hs : 1 ≤ S) (ha : |A| ≤ S^2) (hb : |B| ≤ S^3) :
    mass (num A B u v) (S*den A B u v) ≤ 12 * (mass u (S*v))^4 := by
  have hs₀ : 0 ≤ S := by linarith
  let m := mass u (S*v)
  have hu : |u| ≤ m := le_max_left _ _
  have hv : S * |v| ≤ m := by
    rw [← abs_of_nonneg hs₀, ← abs_mul]
    exact le_max_right _ _
  have hm := (abs_nonneg u).trans hu
  refine max_le ?_ ?_
  · unfold num
    calc
      _ ≤ |u^4| + |2*A*u^2*v^2| + |8*B*u*v^3| + |A^2*v^4| :=
        (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans
          (add_le_add_left (abs_sub _ _) _)) _)
      _ ≤ |u|^4 + 2*S^2*|u|^2*|v|^2 + 8*S^3*|u| *|v|^3 + (S^2)^2*|v|^4 := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num)]
        gcongr
      _ = |u|^4 + 2*|u|^2*(S*|v|)^2 + 8*|u| *(S*|v|)^3 + (S*|v|)^4 := by ring
      _ ≤ m^4 + 2*m^2*m^2 + 8*m*m^3 + m^4 := by gcongr
      _ = 12*m^4 := by ring
  · unfold den
    rw [abs_mul, abs_of_nonneg hs₀, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
    calc
      _ ≤ S * (4 * (|u^3*v| + |A*u*v^3| + |B*v^4|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (by norm_num)) hs₀
      _ ≤ S * (4 * (|u|^3*|v| + S^2*|u| *|v|^3 + S^3*|v|^4)) := by
        simp only [abs_mul, abs_pow]
        gcongr
      _ = 4 * (|u|^3*(S*|v|) + |u| *(S*|v|)^3 + (S*|v|)^4) := by ring
      _ ≤ 4 * (m^3*m + m*m^3 + m^4) := by gcongr
      _ = 12*m^4 := by ring

/-- A point with large abscissa loses at most a factor of sixteen
in the absolute abscissa and a factor of two in the fourth power
height. No division by v is needed. -/
lemma large_step (hs : 1 ≤ S) (ha : |A| ≤ S^2) (hb : |B| ≤ S^3)
    (h : 8*S*|v| ≤ |u|) :
    |u|^4 ≤ 2*|num A B u v| ∧ |den A B u v| ≤ 8 * |u|^3*|v| := by
  have hs₀ : 0 ≤ S := by linarith
  have hx : S*|v| ≤ |u|/8 := by linarith
  constructor
  · have h₁ : |2*A*u^2*v^2| ≤ 2 * |u|^2*(|u|/8)^2 := calc
      _ = 2 * |A| * |u|^2*|v|^2 := by simp [abs_mul,abs_pow]
      _ ≤ 2 * S^2 * |u|^2*|v|^2 := by gcongr
      _ = 2 * |u|^2*(S*|v|)^2 := by ring
      _ ≤ _ := by gcongr
    have h₂ : |8*B*u*v^3| ≤ 8 * |u| *(|u|/8)^3 := calc
      _ = 8 * |B| * |u| * |v|^3 := by simp [abs_mul,abs_pow]
      _ ≤ 8 * S^3 * |u| * |v|^3 := by gcongr
      _ = 8 * |u| *(S*|v|)^3 := by ring
      _ ≤ _ := by gcongr
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    unfold num
    have h₃ : |u|^4 = u^4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    linarith [h₃, show 0 ≤ A^2*v^4 by positivity, show 0 ≤ |u|^4 by positivity,
      le_abs_self (2*A*u^2*v^2), le_abs_self (8*B*u*v^3)]
  · unfold den
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
    calc
      _ ≤ 4 * (|u^3*v| + |A*u*v^3| + |B*v^4|) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (by norm_num)
      _ ≤ 4 * (|u|^3*|v| + S^2*|u| *|v|^3 + S^3*|v|^4) := by
        simp only [abs_mul,abs_pow]
        gcongr
      _ = 4*(|u|^3 + |u| *(S*|v|)^2 + (S*|v|)^3)*|v| := by ring
      _ ≤ 4*(|u|^3 + |u| *(|u|/8)^2 + (|u|/8)^3)*|v| := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ |u|^3*|v| by positivity]

lemma mass_nonneg (u v : ℝ) : 0 ≤ mass u v :=
  (abs_nonneg _).trans (le_max_left _ _)

private lemma small_step (hs : 1 ≤ S) (ha : |A| ≤ S^2) (hb : |B| ≤ S^3)
    (hd : 1 ≤ |disc A B|) (h : |u| < 8*S*|v|) :
    |v|^4 ≤ 1024 * S^3 * mass (num A B u v) (den A B u v) := by
  let M := mass (num A B u v) (den A B u v)
  have hn : |num A B u v| ≤ M := le_max_left _ _
  have he : |den A B u v| ≤ M := le_max_right _ _
  have hm := (abs_nonneg _).trans hn
  have hs₀ : 0 ≤ S := by linarith
  have hv : 0 < |v| := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) (by positivity)
  have k₁ : |4*v*(3*u^2+4*A*v^2)| ≤ 784 * S^2 * |v|^3 := calc
    _ = 4*|v| *|3*u^2+4*A*v^2| := by simp [abs_mul]
    _ ≤ 4*|v| *(|3*u^2| + |4*A*v^2|) := by gcongr; exact abs_add_le _ _
    _ ≤ 4*|v| *(3*(8*S*|v|)^2 + 4*S^2*|v|^2) := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
      gcongr
    _ = _ := by ring
  have k₂ : |-3*u^3+5*A*u*v^2+27*B*v^3| ≤ 1603 * S^3 * |v|^3 := calc
    _ ≤ |-3*u^3| + |5*A*u*v^2| + |27*B*v^3| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 3*(8*S*|v|)^3 + 5*S^2*(8*S*|v|)*|v|^2 + 27*S^3*|v|^3 := by
      simp only [abs_mul, abs_pow, abs_neg,
        abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 5 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 27 by norm_num)]
      gcongr
    _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0 < 4*|v|^3 by positivity)
  calc
    _ = 4*1*|v|^7 := by ring
    _ ≤ 4*|disc A B| *|v|^7 := by gcongr
    _ = |4*disc A B*v^7| := by simp [abs_mul, abs_pow]
    _ ≤ |4*v*(3*u^2 + 4*A*v^2)*num A B u v| +
        |(-3*u^3 + 5*A*u*v^2 + 27*B*v^3)*den A B u v| := by
      rw [bezout]; exact abs_add_le _ _
    _ ≤ 784*S^2*|v|^3*M + 1603*S^3*|v|^3*M := by
      rw [abs_mul, abs_mul _ (den _ _ _ _)]; gcongr
    _ ≤ 784*S^3*|v|^3*M + 1603*S^3*|v|^3*M := by gcongr; norm_num
    _ ≤ _ := by
      change _ ≤ 1024*S^3*M*(4*|v|^3)
      linarith [show 0 ≤ S^3 * |v|^3 * M by positivity]

/-- A coarse lower estimate valid through arbitrarily many iterations. -/
lemma global_step (hs : 1 ≤ S) (ha : |A| ≤ S^2) (hb : |B| ≤ S^3)
    (hd : 1 ≤ |disc A B|) :
    (mass u v)^4 ≤ 2^22 * S^7 * mass (num A B u v) (den A B u v) := by
  have hs₀ : 0 ≤ S := by linarith
  have hm := mass_nonneg (num A B u v) (den A B u v)
  have hv : |v| ≤ 8*S*|v| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  rcases le_or_gt (8*S*|v|) |u| with h | h
  · rw [mass, max_eq_left (hv.trans h)]
    exact (large_step hs ha hb h).1.trans
      (mul_le_mul (by linarith [one_le_pow₀ hs (n:=7)]) (le_max_left _ _) (abs_nonneg _) (by positivity))
  · calc
      _ ≤ (8*S*|v|)^4 := pow_le_pow_left₀ (mass_nonneg _ _) (max_le h.le hv) 4
      _ = (8*S)^4*|v|^4 := by ring
      _ ≤ (8*S)^4*(1024*S^3*mass (num A B u v) (den A B u v)) :=
        mul_le_mul_of_nonneg_left (small_step hs ha hb hd h) (by positivity)
      _ = _ := by ring

end TwoMarked.Repulsion
