import SingularFlagsHessian
import SingularFlagsLie

/-! # The smooth discriminant locus

For a tensor at a smooth zero of the discriminant, simultaneous binary
coordinate changes put the unique singular flag in the standard chart.
The argument is valid over the ground field and in every characteristic. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [Field K]

/-- In characteristic two the quartic discriminant has zero differential. -/
theorem two_ne_zero {B : Mat K} (hs : Smooth B) : (2:K) ≠ 0 := by
  intro h2
  apply grad_not_zero hs 0
  have h4 : (4:K) = 0 := by linear_combination 2*h2
  have h6 : (6:K) = 0 := by linear_combination 3*h2
  have h8 : (8:K) = 0 := by linear_combination 4*h2
  have h12 : (12:K) = 0 := by linear_combination 6*h2
  have h16 : (16:K) = 0 := by linear_combination 8*h2
  have h18 : (18:K) = 0 := by linear_combination 9*h2
  have h54 : (54:K) = 0 := by linear_combination 27*h2
  have h64 : (64:K) = 0 := by linear_combination 32*h2
  have h80 : (80:K) = 0 := by linear_combination 40*h2
  have h108 : (108:K) = 0 := by linear_combination 54*h2
  have h144 : (144:K) = 0 := by linear_combination 72*h2
  have h160 : (160:K) = 0 := by linear_combination 80*h2
  have h192 : (192:K) = 0 := by linear_combination 96*h2
  have h256 : (256:K) = 0 := by linear_combination 128*h2
  have h288 : (288:K) = 0 := by linear_combination 144*h2
  have h384 : (384:K) = 0 := by linear_combination 192*h2
  have h768 : (768:K) = 0 := by linear_combination 384*h2
  simp [grad,h2,h4,h6,h8,h12,h16,h18,h54,h64,h80,h108,h144,h160,h192,h256,h288,h384,h768]

theorem exists_flag {B : Mat K} (hs : Smooth B) :
    ∃ g : Fin 4 → Orbit.Small K, (∀ i, (g i).det = 1) ∧ Centered (transform g B) ∧
      Pairs (transform g B) ∧ (hessian (transform g B)).det ≠ 0 ∧
      tangent (transform g B) (Matrix.single 0 0 1) ≠ 0 := by
  obtain ⟨g,hg,hr⟩ := stationary_rows hs
  have ha := aligned_of_rows (two_ne_zero hs) hg hr
  have hs' := smooth_transform hg hs
  have hc := centered_of_aligned ha hs'
  exact ⟨g,hg,hc,pairs hc hs',hessian_nonsingular hc hs',constant_nonzero ha hs'⟩

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.exists_flag
