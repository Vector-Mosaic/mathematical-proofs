import Division

/-!
# Archimedean size of the division roots

For a root of the completed cubic g, its distance from each of the
three marked abscissas is large if the root itself is large. The
factored equation then bounds all complex roots simultaneously.
-/

noncomputable section
namespace TwoMarked.Division
open UpperBound

private lemma complex_int_bound {n : ℤ} {M : ℕ} (h : n.natAbs ≤ M) :
    ‖(n:ℂ)‖ ≤ (M:ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast h

theorem complex_cubic_bound {x : Label} {H : ℕ} (hx : x ∈ family H)
    {z : ℂ} (hz : cubic x z = 0) : ‖z‖ ≤ 4 * (H:ℝ)^2 := by
  obtain ⟨ha,hb,hr,hs,hh,_⟩ := mem_family.mp hx
  by_contra! h
  have h0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) h
  have eq : 4*((z-x.2.2.1)*(z-x.2.2.2)*(z-third x)) = -(x.1*z+x.2.1)^2 := by
    unfold cubic at hz
    linear_combination 4*hz
  have hq (q : ℤ) (hq : q.natAbs ≤ H^2) : 3*‖z‖/4 ≤ ‖z-q‖ := by
    have hq' := complex_int_bound hq
    rw [Nat.cast_pow] at hq'
    linarith [norm_sub_norm_le z (q:ℂ)]
  have hl : ‖(x.1:ℂ)*z+x.2.1‖ ≤ 2 * (H:ℝ) * ‖z‖ := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    have hbb := complex_int_bound hb
    rw [Nat.cast_pow] at hbb
    have haa := complex_int_bound ha
    calc
      _ ≤ (H:ℝ)*‖z‖ + (H:ℝ)^3 := by gcongr
      _ = (H:ℝ)*‖z‖ + (H:ℝ)*(H:ℝ)^2 := by ring
      _ ≤ (H:ℝ)*‖z‖ + (H:ℝ)*‖z‖ := by gcongr; linarith [sq_nonneg (H:ℝ)]
      _ = _ := by ring
  have hlim : 4*(3*‖z‖/4 * (3*‖z‖/4) * (3*‖z‖/4)) ≤ (2*(H:ℝ)*‖z‖)^2 := by
    calc
      _ ≤ 4*(‖z-x.2.2.1‖ * ‖z-x.2.2.2‖ * ‖z-third x‖) := by
        gcongr
        · exact hq _ hr
        · exact hq _ hs
        · exact hq _ hh
      _ = ‖(x.1:ℂ)*z+x.2.1‖^2 := by
        simpa only [norm_mul, Complex.norm_ofNat, norm_neg, norm_pow] using congrArg norm eq
      _ ≤ _ := by gcongr
  linarith only [hlim, mul_pos (sub_pos.mpr h) (sq_pos_of_pos h0),
    pow_pos h0 3]

theorem complex_root_bound {x : Label} {H : ℕ} (hx : x ∈ family H)
    {z : ℂ} (hz : z^3 + (coeff x).1 * z + (coeff x).2 = 0) :
    ‖z‖ ≤ 147 * (H:ℝ)^2 := by
  let t : ℂ := (z - 3 * (x.1 : ℂ)^2)/36
  have ht : 36*t + 3*(x.1:ℂ)^2 = z := by unfold t; ring
  have hc : cubic x t = 0 := by
    have he := root_shift x t
    rw [ht,hz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have hb := complex_cubic_bound hx hc
  have ha := complex_int_bound (mem_family.mp hx).1
  rw [← ht]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]
  calc
    _ ≤ 36*(4*(H:ℝ)^2) + 3*(H:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem root_size {N : ℕ} {x : Label} (hx : x ∈ below Set.univ N)
    (hN : 1 ≤ Nat.nthRoot 12 N) {K : Type*} [Field K] {z : K}
    (hz : z^3 + (coeff x).1 * z + (coeff x).2 = 0) (φ : K →+* ℂ) :
    ‖φ z‖ ≤ 1024 * (Nat.nthRoot 12 N:ℝ)^2 := by
  have h := congrArg φ hz
  simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at h
  obtain ⟨_,hh,hd⟩ := mem_below.mp hx
  have hs : x ∈ family (2*Nat.nthRoot 12 N) :=
    mem_height.mpr ⟨hh.trans ((Nat.lt_pow_nthRoot_add_one (by decide : 12 ≠ 0) N).le.trans
      (Nat.pow_le_pow_left (by omega) 12)),hd⟩
  refine (complex_root_bound hs h).trans ?_
  push_cast
  nlinarith [sq_nonneg (Nat.nthRoot 12 N:ℝ)]

end TwoMarked.Division
