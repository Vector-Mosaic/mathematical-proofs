import Packing
import PackingFinite

/-! # Uniform spherical code bounds in real inner product spaces

The finite trace argument works for all sufficiently large dimensions. Padding
orthonormal coordinates with a fixed number of zeros supplies one constant for
all dimensions. This includes the real span of nontorsion points with its
canonical height pairing. -/

noncomputable section
open scoped RealInnerProductSpace
namespace TwoMarked.Packing

open Filter CodeRate

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def padded (N : ℕ) (x : E) : Point (Module.finrank ℝ E + N) :=
  Fin.append (fun i => ⟪x, stdOrthonormalBasis ℝ E i⟫) (fun _ => 0)

private theorem dp_padded (N : ℕ) (x y : E) :
    dp (padded N x) (padded N y) = ⟪x,y⟫ := by
  rw [dp, Fin.sum_univ_add]
  simp only [padded, Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner x y]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]
end Coordinates

universe u v

/-- The Kabatiansky–Levenshtein exponential estimate. The bound is uniform
in the dimension and in the finite type indexing the code. -/
theorem code_uniform {c R : ℝ} (hc : 0 < c) (hc1 : c < 1) (hR : rate c < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {ι : Type v} [Fintype ι] (x : ι → E),
      (∀ i, ‖x i‖ = 1) → (∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ c) →
      (Fintype.card ι : ℝ) ≤ C * Real.exp (R * Module.finrank ℝ E) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_bound hc hc1 (sub_pos.mpr hR)).and (eventually_ge_atTop 3))
  refine ⟨Real.exp (R*N), Real.exp_pos _, ?_⟩
  intro E _ _ _ ι _ x hu hs
  obtain ⟨hbound,hn⟩ := hN (Module.finrank ℝ E + N) (Nat.le_add_left _ _)
  have hcode := finite_code hc hc1 hn (fun i => padded N (x i))
    (fun i => by rw [dp_padded, real_inner_self_eq_norm_sq, hu i, one_pow])
    (fun i j hij => by rw [dp_padded]; exact hs i j hij)
  have h := hbound _ hcode
  rw [add_sub_cancel, Nat.cast_add, mul_add, Real.exp_add, mul_comm] at h
  exact h

/-- This is the uniform estimate for the cap, with the lost factor of one
dimension already absorbed into the constant. -/
theorem cap_uniform {R : ℝ} (hR : rate (1/3) < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {ι : Type v} [Fintype ι] (x : ι → E) (z : E),
      ‖z‖ = 1 → (∀ i, ‖x i‖ = 1) → (∀ i, 1/2 ≤ ⟪x i,z⟫) →
      (∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1/2) →
      (Fintype.card ι : ℝ) ≤ C * Real.exp (R * Module.finrank ℝ E) := by
  obtain ⟨C,hC,hbound⟩ := code_uniform.{u,v} (by norm_num) (by norm_num) hR
  refine ⟨C * Real.exp R, by positivity, ?_⟩
  intro E _ _ _ ι _ x z hz hu hcap hs
  obtain ⟨hu',hs'⟩ := cap_code x z hz hu hcap hs
  rw [show (4*(1/2:ℝ)-1)/3 = 1/3 by norm_num] at hs'
  have h := hbound _ hu' hs'
  rw [lifted_finrank, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add] at h
  exact h.trans_eq (by ring)

#print axioms code_uniform
#print axioms cap_uniform

end TwoMarked.Packing
