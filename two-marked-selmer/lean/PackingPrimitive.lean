import ClassBoundPoints
import ComponentShort

/-! # A short cubic with a primitive root has no rational root -/

noncomputable section
namespace TwoMarked.ClassBound
open Polynomial Component

variable {K : Type*} [Field K] [NumberField K]

private theorem not_quadratic (hd : Module.finrank ℚ K = 3)
    {z : K} (hg : Algebra.adjoin ℚ ({z}:Set K) = ⊤) (a b : ℚ) :
    z^2 + (a:K)*z + (b:K) ≠ 0 := by
  intro h
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral z) hg
  have hp : pb.dim = 3 := pb.finrank.symm.trans hd
  let f : ℚ[X] := X^2 + C a * X + C b
  have hf : f.natDegree = 2 := by unfold f; compute_degree!
  have h₀ : f ≠ 0 := by intro he; simp [he] at hf
  have hz : aeval pb.gen f = 0 := by
    rw [show pb.gen = z from rfl]
    simpa [f] using h
  have := pb.dim_le_natDegree_of_root h₀ hz
  omega

theorem primitive_no_rat (hd : Module.finrank ℚ K = 3)
    {A B : ℤ} {z : K} (hz : z^3 + (A:K)*z + B = 0)
    (hg : Algebra.adjoin ℚ ({z}:Set K) = ⊤) : ¬ ∃ x : ℚ, x^3 + (A:ℚ)*x + B = 0 := by
  rintro ⟨x,hx⟩
  have hx' : (x:K)^3 + A*(x:K) + B = 0 := by
    simpa using congrArg (algebraMap ℚ K) hx
  have h : (z-(x:K)) * (z^2 + (x:K)*z + ((x:K)^2+A)) = 0 := by
    linear_combination hz - hx'
  rcases mul_eq_zero.mp h with h|h
  · apply not_quadratic hd hg (-x) 0
    rw [sub_eq_zero.mp h]
    push_cast
    ring
  · apply not_quadratic hd hg x (x^2+A)
    simpa using h

theorem short_disc (A B : ℤ) : (short A B).Δ = -16 * (4*A^3 + 27*B^2) := by
  simp only [short, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem short_disc_ne {A B : ℤ} (hn : ¬ ∃ x : ℚ, x^3 + (A:ℚ)*x + B = 0) :
    (short A B).Δ ≠ 0 := by
  intro h
  rw [short_disc] at h
  have he : (4:ℚ)*A^3 + 27*B^2 = 0 := by
    exact_mod_cast (mul_eq_zero.mp h).resolve_left (by decide)
  by_cases ha : (A:ℚ) = 0
  · rw [ha] at he
    have hb : (B:ℚ) = 0 := by nlinarith
    exact hn ⟨0, by simp [hb]⟩
  · apply hn
    refine ⟨-3*(B:ℚ)/(2*A), ?_⟩
    field_simp
    linear_combination -B * he

theorem short_disc_size {H : ℝ} (hH : 1 ≤ H) {A B : ℤ}
    (ha : |(A:ℝ)| ≤ H^4) (hb : |(B:ℝ)| ≤ H^6) :
    ((2*(short A B).Δ.natAbs:ℕ):ℝ) ≤ 992 * H^12 := by
  have hp : 0 < H := zero_lt_one.trans_le hH
  rw [short_disc, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  push_cast
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  calc
    _ ≤ 2 * (16 * (|4*(A:ℝ)^3| + |27*(B:ℝ)^2|)) := by gcongr; exact abs_add_le .. 
    _ ≤ 2 * (16 * (4 * (H^4)^3 + 27 * (H^6)^2)) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_of_pos (by norm_num : (0:ℝ) < 27)]
      gcongr
    _ = _ := by ring

end TwoMarked.ClassBound
