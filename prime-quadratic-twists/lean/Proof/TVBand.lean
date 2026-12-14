import TauCeti.NumberTheory.ModularForms.FiniteZeros
import TauCeti.NumberTheory.ModularForms.Degeneracy

/-!
# A high horizontal band for a nonzero modular form

On a fixed band well above its last zeros, the weight-two invariant
norm has a positive minimum. The bottom row of a matrix controls
exactly when a horizontal interval maps into that band.
-/

noncomputable section
namespace PrimeTwists.Moment
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped Classical MatrixGroups UpperHalfPlane

abbrev Form (N : ℕ) := CuspForm ((Gamma1 N).map (mapGL ℝ)) 2

def line (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

@[simp] theorem line_im (y : ℝ) (hy : 0 < y) (x : ℝ) : (line y hy x).im = y := by
  simp [line, UpperHalfPlane.im]

theorem continuous_line (y : ℝ) (hy : 0 < y) : Continuous (line y hy) := by
  apply continuous_induced_rng.mpr
  change Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I
  fun_prop

variable {N : ℕ} (f : Form N)

theorem high_band (hf : f ≠ 0) :
    ∃ H b : ℝ, 2 ≤ H ∧ 0 < b ∧ ∀ z : ℍ, H / 2 ≤ z.im → z.im ≤ 64*H →
      b ≤ (z.im * ‖f z‖)^2 := by
  have hne : (⇑f : ℍ → ℂ) ≠ 0 := fun he => hf (DFunLike.ext' he)
  obtain ⟨h, hh⟩ := TauCeti.ModularForm.exists_height_nonvanishing one_pos
    (one_mem_strictPeriods_Gamma1_map N) hne
  let H := max 2 (2*h)
  have hH : 2 ≤ H := le_max_left _ _
  have h₀ : h ≤ H/2 := by linarith [show 2*h ≤ H from le_max_right _ _]
  let S := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (H / 2) (64*H)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let w : S → ℍ := fun u => line u.1.2 (lt_of_lt_of_le (by linarith : 0 < H / 2)
    u.property.2.1) u.1.1
  have hw : Continuous w := by
    apply continuous_induced_rng.mpr
    change Continuous fun u : S => (u.1.1 : ℂ) + (u.1.2 : ℂ) * Complex.I
    fun_prop
  let F : S → ℝ := fun u => ((w u).im * ‖f (w u)‖)^2
  have hF : Continuous F := ((continuous_im.comp hw).mul
    ((ModularFormClass.continuous f).comp hw).norm).pow 2
  have hn : (Set.univ : Set S).Nonempty :=
    ⟨⟨(0, H/2), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by dsimp; linarith⟩⟩⟩, Set.mem_univ _⟩
  obtain ⟨u, -, hmin⟩ := isCompact_univ.exists_isMinOn hn hF.continuousOn
  have hfu : f (w u) ≠ 0 := hh _ (by
    rw [UpperHalfPlane.coe_im, show (w u).im = u.1.2 from line_im _ _ _]
    exact h₀.trans u.property.2.1)
  refine ⟨H, F u, hH, pow_pos (mul_pos (w u).im_pos (norm_pos_iff.mpr hfu)) _, ?_⟩
  intro z hz hz'
  let v : S := ⟨(Int.fract z.re,z.im), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,hz,hz'⟩⟩
  have him : (w v).im = z.im := line_im _ _ _
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map N)
  have heq : (w v : ℂ) + ⌊z.re⌋ • ((1 : ℝ) : ℂ) = (z : ℂ) := by
    change ((Int.fract z.re : ℝ) : ℂ) + (z.im : ℂ)*Complex.I + _ = _
    apply Complex.ext <;> simp [zsmul_eq_mul]
  have hv := hper.zsmul ⌊z.re⌋ (w v : ℂ)
  rw [heq, Function.comp_apply, Function.comp_apply, ofComplex_apply, ofComplex_apply] at hv
  have hb : F u ≤ F v := hmin (Set.mem_univ v)
  simpa only [F, him, ← hv] using hb

theorem transformed_height (z : ℍ) (γ : SL(2, ℤ)) :
    ((mapGL ℝ γ) • z).im = z.im / Complex.normSq (denom (mapGL ℝ γ) z) := by
  rw [im_smul_eq_div_normSq]
  simp

theorem invariant (z : ℍ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N) :
    ((mapGL ℝ γ) • z).im * ‖f ((mapGL ℝ γ) • z)‖ = z.im * ‖f z‖ := by
  have hm : mapGL ℝ γ ∈ (Gamma1 N).map (mapGL ℝ) := ⟨γ,hγ,rfl⟩
  rw [transformed_height, SlashInvariantForm.slash_action_eqn'' f hm, norm_mul, norm_zpow,
    Complex.normSq_eq_norm_sq, zpow_ofNat]
  have hd := norm_ne_zero_iff.mpr (denom_ne_zero (mapGL ℝ γ) z)
  field_simp

theorem matrix_for_row {a c : ℕ} (ha : a.Coprime c) (hc : N ∣ c)
    (hd : (N : ℤ) ∣ (a : ℤ) - 1) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma1 N ∧ γ 1 0 = -(c:ℤ) ∧ γ 1 1 = (a:ℤ) := by
  obtain ⟨u,v,h⟩ := ha.isCoprime
  let γ : SL(2, ℤ) := ⟨!![u,v;-(c:ℤ),a], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination h⟩
  refine ⟨γ, mem_Gamma1_of_dvd_lowerRow ?_ hd, rfl, rfl⟩
  exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hc)

theorem denominator {x y : ℝ} (hy : 0 < y) {γ : SL(2, ℤ)} {a c : ℕ}
    (hc : γ 1 0 = -(c:ℤ)) (ha : γ 1 1 = (a:ℤ)) :
    Complex.normSq (denom (mapGL ℝ γ) (line y hy x)) =
      ((c:ℝ) * x - (a:ℝ))^2 + ((c:ℝ) * y)^2 := by
  have hc' : (mapGL ℝ γ) 1 0 = -(c:ℝ) := by
    simp [mapGL_coe_matrix, hc]
  have ha' : (mapGL ℝ γ) 1 1 = (a:ℝ) := by
    simp [mapGL_coe_matrix, ha]
  simp [denom, line, Complex.normSq_apply, hc', ha']
  ring

#print axioms high_band
#print axioms invariant
#print axioms matrix_for_row
#print axioms denominator

end PrimeTwists.Moment
