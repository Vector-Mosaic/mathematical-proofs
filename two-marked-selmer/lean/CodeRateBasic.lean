import Mathlib

/-!
# From finite spherical code bounds to the sharp rate

Use the entropy of the exact binomial coefficient, with the real parameter
chosen before the dimension. There is no integer rounding loss in the upper
bound for the chosen degree.
-/

noncomputable section
namespace TwoMarked.CodeRate

open Filter Real Topology

/-- Entropy of the stars-and-bars binomial coefficient per dimension. -/
def entropy (v : ℝ) : ℝ := (1+v) * log (1+v) - v * log v

/-- The dimension-normalized threshold for cosine c. -/
def threshold (c : ℝ) : ℝ := (1 / √(1-c^2) - 1) / 2

def rate (c : ℝ) : ℝ := entropy (threshold c)

lemma entropy_continuousAt {v : ℝ} (hv : 0 < v) : ContinuousAt entropy v := by
  unfold entropy
  have h₁ : 1 + v ≠ 0 := by positivity
  have h₂ : v ≠ 0 := hv.ne'
  fun_prop

lemma threshold_pos {c : ℝ} (hc : 0 < c) (h₁ : c < 1) :
    0 < threshold c := by
  have hs : 0 < 1 - c^2 := by nlinarith
  have h₂ : √(1-c^2) < 1 := (Real.sqrt_lt hs.le (by norm_num : (0:ℝ) ≤ 1)).mpr (by nlinarith)
  have h₃ : 1 < 1 / √(1-c^2) := (one_lt_div (by positivity)).mpr h₂
  exact div_pos (sub_pos.mpr h₃) (by norm_num)

lemma rate_continuousAt {c : ℝ} (hc : 0 < c) (h₁ : c < 1) : ContinuousAt rate c := by
  apply (entropy_continuousAt (threshold_pos hc h₁)).comp
  unfold threshold
  have h : √(1-c^2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith : 0 < 1-c^2)).ne'
  fun_prop

/-- A single term of the binomial theorem gives the entropy upper bound. -/
theorem choose_le_entropy {d k : ℕ} {v : ℝ} (hv : 0 < v) (hk : (k : ℝ) ≤ v * d) :
    ((d+k).choose k : ℝ) ≤ exp (entropy v * d) := by
  have h₁ : (v^k : ℝ) * ((d+k).choose k : ℝ) ≤ (v+1)^(d+k) := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (f := fun i => v ^ i * ↑((d+k).choose i))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : k < d+k+1))
  have h₂ : 0 < ((d+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ d+k)
  have h₃ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) h₂.ne', Real.log_pow, Real.log_pow,
      add_comm v 1, Nat.cast_add] at h₃
  have h₄ : 0 ≤ log (1+v) - log v := sub_nonneg.mpr (Real.log_le_log hv (by linarith))
  rw [← Real.log_le_iff_le_exp h₂]
  unfold entropy
  nlinarith only [h₃, mul_le_mul_of_nonneg_right hk h₄]


/-- Forward and backward coefficients for normalized Gegenbauer polynomials. -/
def a (n j : ℕ) : ℝ := ((n:ℝ)-2+j)/((n:ℝ)-2+2*(j:ℝ))

def b (n j : ℕ) : ℝ := (j:ℝ)/((n:ℝ)-2+2*(j:ℝ))

end TwoMarked.CodeRate
