import TVBand
import TVPack

/-!
# A lower bound on the horizontal mean independent of the scale

At height 1 / (H (NR)²), the interval after each selected fraction
is carried to the band of heights from H/2 to 64H.
-/

noncomputable section
namespace PrimeTwists.Moment
open MeasureTheory Set Filter Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped Classical MatrixGroups UpperHalfPlane Topology

private theorem band_bounds {a c D H x y : ℝ} (hc : 0 < c) (hc₀ : c ≤ D)
    (hc₁ : D ≤ 8*c) (hH : 0 < H) (hy : 0 < y) (he : y * D^2 * H = 1)
    (hx : x ∈ Ioc (a / c) (a / c + y)) :
    H/2 ≤ y / ((c*x-a)^2 + (c*y)^2) ∧
      y / ((c*x-a)^2 + (c*y)^2) ≤ 64*H := by
  have hD := hc.trans_le hc₀
  have hz : 0 < (c*x-a)^2 + (c*y)^2 := by positivity
  have hw : H * (D*y)^2 = y := by
    linear_combination y * he
  have hx₀ : 0 ≤ c*x-a := by linarith [(div_lt_iff₀ hc).mp hx.1]
  have hx₁ : c*x-a ≤ c*y := by
    have hh := mul_le_mul_of_nonneg_left hx.2 hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at hh
    linarith
  have hcy := mul_le_mul_of_nonneg_right hc₀ hy.le
  constructor
  · rw [le_div_iff₀ hz]
    calc
      _ ≤ H/2 * ((D*y)^2 + (D*y)^2) := by gcongr; linarith
      _ = y := by linear_combination hw
  · rw [div_le_iff₀ hz]
    calc
      y = H * (D*y)^2 := hw.symm
      _ ≤ H * (8*c*y)^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hH.le (sq_nonneg (c*x-a))]

def height (N R : ℕ) (H : ℝ) := 1 / (H * (↑(N*R) : ℝ)^2)

variable {N R : ℕ} [NeZero N] {H b : ℝ}

theorem height_pos (N : ℕ) [NeZero N] (hH : 0 < H) (hR : 0 < R) :
    0 < height N R H := by
  have := NeZero.pos N
  unfold height
  positivity

theorem height_zero (N : ℕ) [NeZero N] (hH : 0 < H) :
    Tendsto (fun R => height N R H) atTop (𝓝 0) := by
  simp only [height, one_div, Nat.cast_mul]
  have ht : Tendsto (fun R : ℕ => (N:ℝ) * R) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast NeZero.pos N)
  exact tendsto_inv_atTop_zero.comp
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).const_mul_atTop hH)

theorem mean_lower (f : Form N) (hH : 2 ≤ H) (hb : 0 < b)
    (hband : ∀ z : ℍ, H/2 ≤ z.im → z.im ≤ 64*H → b ≤ (z.im * ‖f z‖)^2) (hR : 0 < R) :
    b / (H * (N:ℝ)^2) ≤ ∫ x in Ioc (0 : ℝ) 65,
      (height N R H * ‖f (line (height N R H) (height_pos N (lt_of_lt_of_le (by norm_num) hH) hR) x)‖)^2 := by
  have hN := NeZero.pos N
  have hp : 0 < H := by linarith
  let y := height N R H
  have hy : 0 < y := height_pos N hp hR
  have hd : 1 ≤ (↑(N*R) : ℝ) := by exact_mod_cast Nat.mul_pos hN hR
  have he : y * (↑(N*R) : ℝ)^2 * H = 1 := by
    unfold y height
    field_simp
  have hw : y * (↑(N*R) : ℝ)^2 ≤ 1 := by
    nlinarith [show 0 ≤ y * (↑(N*R) : ℝ)^2 by positivity]
  have hy' : y ≤ 1 := (le_mul_of_one_le_right hy.le (one_le_pow₀ hd)).trans hw
  have hconst : b / (H * (N:ℝ)^2) = (R:ℝ)^2*y*b := by
    unfold y height
    push_cast
    field_simp
  rw [hconst]
  refine packed_mean hy hy' hw _ ?_ (fun _ => sq_nonneg _) hb.le ?_
  · exact (continuous_const.mul
      ((ModularFormClass.continuous f).comp (continuous_line y hy)).norm).pow _
  intro i hi x hx
  obtain ⟨hc,hc₁,hc₂,_⟩ := row_bounds hi
  have hnc : N ∣ rowC N i := dvd_mul_right _ _
  have hna : (N:ℤ) ∣ (rowA N i:ℤ) - 1 := by
    simp [rowA]
  obtain ⟨γ,hγ,hcγ,haγ⟩ := matrix_for_row (row_coprime hi) hnc hna
  let z := line y hy x
  have hi' : H/2 ≤ (mapGL ℝ γ • z).im ∧ (mapGL ℝ γ • z).im ≤ 64*H := by
    rw [transformed_height, show z = line y hy x from rfl, denominator hy hcγ haγ, line_im]
    exact band_bounds (by exact_mod_cast hc) (by exact_mod_cast hc₁) (by exact_mod_cast hc₂)
      hp hy he hx
  have hh := hband _ hi'.1 hi'.2
  rw [invariant f _ _ hγ, show z.im = y from line_im y hy x] at hh
  exact hh

#print axioms mean_lower
#print axioms height_zero

end PrimeTwists.Moment
