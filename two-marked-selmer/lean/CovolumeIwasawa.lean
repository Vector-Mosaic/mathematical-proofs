import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Modular
import Mathlib.Tactic

/-!
# Iwasawa coordinates on SL₂(ℝ)

A matrix g is determined by its action on i and the residual element of SO₂.
The homeomorphism below takes a point and a unit complex number to the
upper triangular section followed by the corresponding rotation.
-/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace TwoMarked.Covolume

def rot (u : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(u : ℂ).re, (u : ℂ).im; -(u : ℂ).im, (u : ℂ).re]

def rotation : Circle →* SL(2,ℝ) where
  toFun u := ⟨!![(u : ℂ).re, (u : ℂ).im; -(u : ℂ).im, (u : ℂ).re], by
    rw [det_fin_two]
    simpa [Complex.normSq_apply, sub_eq_add_neg] using Circle.normSq_coe u⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change rot (u*v) = rot u * rot v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] theorem rotation_matrix (u : Circle) :
    (rotation u).1 = !![(u : ℂ).re, (u : ℂ).im; -(u : ℂ).im, (u : ℂ).re] := rfl

theorem rotation_injective : Function.Injective rotation := by
  intro x y h
  apply Circle.coe_injective
  apply Complex.ext
  · exact congrArg (fun k : SL(2,ℝ) => k 0 0) h
  · exact congrArg (fun k : SL(2,ℝ) => k 0 1) h

set_option backward.isDefEq.respectTransparency.types false in
@[fun_prop] theorem rotation_continuous : Continuous rotation := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  have h : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  fin_cases i <;> fin_cases j <;> simp only [Function.comp_apply, rotation_matrix] <;>
    first | exact Complex.continuous_re.comp h | exact Complex.continuous_im.comp h |
      exact (Complex.continuous_im.comp h).neg

theorem fixes_I_iff (g : SL(2,ℝ)) :
    g • I = I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  have hd : (↑(g 1 0) : ℂ)*Complex.I + g 1 1 ≠ 0 := by
    simpa [UpperHalfPlane.denom] using (UpperHalfPlane.denom_ne_zero g I)
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply, coe_I, div_eq_iff hd, Complex.ext_iff,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

@[simp] theorem rotation_I (u : Circle) : rotation u • I = I :=
  (fixes_I_iff _).2 ⟨rfl, by change (u:ℂ).im = - -(u:ℂ).im; rw [neg_neg]⟩

theorem exists_rotation (g : SL(2,ℝ)) (h : g • I = I) :
    ∃ u : Circle, rotation u = g := by
  obtain ⟨ha,hb⟩ := (fixes_I_iff g).mp h
  have hdet := g.property
  rw [det_fin_two, ← ha, show g 1 0 = -(g 0 1) by linarith] at hdet
  have hu : Complex.normSq ⟨g 0 0, g 0 1⟩ = 1 := by
    rw [Complex.normSq_apply]
    simpa only [mul_neg, sub_neg_eq_add] using hdet
  refine ⟨⟨⟨g 0 0,g 0 1⟩, ?_⟩,?_⟩
  · change (⟨g 0 0, g 0 1⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, hu, Real.sqrt_one]
  · ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (neg_eq_iff_eq_neg.mpr hb)
    · exact ha

def iwasawa (x : ℍ × Circle) : SL(2,ℝ) := x.1.toSL2R * rotation x.2

@[simp] theorem iwasawa_I (x : ℍ × Circle) : iwasawa x • I = x.1 := by
  rw [iwasawa, mul_smul, rotation_I, toSL2R_smul_I]

theorem iwasawa_bijective : Function.Bijective iwasawa := by
  constructor
  · intro x y h
    have h₁ : x.1 = y.1 := by rw [← iwasawa_I x, h, iwasawa_I]
    apply Prod.ext h₁
    rw [iwasawa, iwasawa, h₁] at h
    exact rotation_injective (mul_left_cancel h)
  · intro g
    obtain ⟨u,hu⟩ := exists_rotation ((g • I).toSL2R⁻¹ * g)
      (by rw [mul_smul, inv_smul_eq_iff, toSL2R_smul_I])
    exact ⟨(g • I,u), by simp [iwasawa, hu]⟩

@[fun_prop] theorem iwasawa_continuous : Continuous iwasawa :=
  (continuous_toSL2R.comp continuous_fst).mul (rotation_continuous.comp continuous_snd)

def coords : (ℍ × Circle) ≃ₜ SL(2,ℝ) where
  toEquiv := Equiv.ofBijective iwasawa iwasawa_bijective
  continuous_toFun := iwasawa_continuous
  continuous_invFun := by
    let e := Equiv.ofBijective iwasawa iwasawa_bijective
    have inv (g : SL(2,ℝ)) : iwasawa (e.symm g) = g := e.apply_symm_apply g
    have hf : (fun g => (e.symm g).1) = (fun g => g • I) := funext fun g => by
      rw [← iwasawa_I, inv]
    refine Continuous.prodMk (f := fun g => (e.symm g).1) (g := fun g => (e.symm g).2) ?_ ?_
    · rw [hf]; fun_prop
    · apply (rotation_continuous.isClosedEmbedding rotation_injective).isEmbedding.continuous_iff.mpr
      have he : (rotation ∘ fun g => (e.symm g).2) =
          fun g => (g • I).toSL2R⁻¹ * g := by
        ext1 g
        rw [Function.comp_apply, eq_inv_mul_iff_mul_eq, ← congrFun hf g]
        exact inv g
      rw [he]
      exact (continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul continuous_id


abbrev Turn := AddCircle (2 * Real.pi)

scoped instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def spin (t : Turn) : SL(2,ℝ) := rotation (AddCircle.homeomorphCircle' t)

theorem spin_add (t u : Turn) : spin (t + u) = spin t * spin u := by
  rw [spin, spin, spin, ← map_mul]
  exact congrArg rotation (Real.Angle.toCircle_add t u)

theorem spin_zero : spin 0 = 1 := by
  rw [spin, show AddCircle.homeomorphCircle' 0 = 1 from Real.Angle.toCircle_zero, map_one]

theorem spin_pi : spin (Real.pi : Turn) = -1 := by
  have hp : Circle.exp Real.pi = -1 := Circle.coe_injective Complex.exp_pi_mul_I
  rw [spin, AddCircle.homeomorphCircle'_apply_mk, hp]
  apply SpecialLinearGroup.ext
  intro i j
  change rot (-1) i j = -((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  fin_cases i <;> fin_cases j <;> simp [rot]

def frame : (ℍ × Turn) ≃ₜ SL(2,ℝ) :=
  ((Homeomorph.refl ℍ).prodCongr AddCircle.homeomorphCircle').trans coords

theorem frame_mk (z : ℍ) (t : Turn) : frame (z,t) = z.toSL2R * spin t := rfl

theorem frame_I (x : ℍ × Turn) : frame x • I = x.1 :=
  iwasawa_I (x.1,AddCircle.homeomorphCircle' x.2)

theorem frame_fst (g : SL(2,ℝ)) : (frame.symm g).1 = g • I :=
  (frame_I _).symm.trans (by rw [frame.apply_symm_apply])

def twist (g : SL(2,ℝ)) (z : ℍ) : Turn := (frame.symm (g * z.toSL2R)).2

@[fun_prop] theorem twist_continuous (g : SL(2,ℝ)) : Continuous (twist g) :=
  (frame.symm.continuous.comp (continuous_const.mul continuous_toSL2R)).snd

theorem frame_twist (g : SL(2,ℝ)) (z : ℍ) :
    frame (g • z, twist g z) = g * z.toSL2R := by
  apply frame.symm.injective
  rw [frame.symm_apply_apply]
  apply Prod.ext
  · rw [frame_fst, mul_smul, toSL2R_smul_I]
  · rfl

theorem frame_translate (g : SL(2,ℝ)) (z : ℍ) (t : Turn) :
    frame (g • z, twist g z + t) = g * frame (z,t) := by
  rw [frame_mk, spin_add, ← mul_assoc, ← frame_mk, frame_twist, mul_assoc, frame_mk]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.frame_translate
