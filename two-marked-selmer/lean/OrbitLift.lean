import OrbitPoint
import OrbitKernel

/-! A lift with prescribed first projective map. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

def shiftAt (B : Mat K) (u c : K) (g : G K) : Prop :=
  ∃ f : G' K, project f = g ∧ g • B = B ∧
    ∃ t : K, t ≠ 0 ∧ f.val 0 = t • xMatrix u c

theorem trace_zero_square (A : Small K) (h : A 0 0 + A 1 1 = 0) :
    A*A = (-A.det) • (1 : Small K) := by
  have he : A 1 1 = -A 0 0 := by linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,det_fin_two,Fin.sum_univ_two,he] <;> ring

theorem lift_shift {B : Mat K} {u c : K} {A C D : Small K}
    (hm : pair (xMatrix u c) A * B = B * (pair C D)ᵀ)
    (hd : (xMatrix u c).det * A.det = C.det * D.det)
    (hn : C.det * D.det ≠ 0)
    (hc : C 0 0 + C 1 1 = 0) (hd' : D 0 0 + D 1 1 = 0) :
    ∃ g : G K, shiftAt B u c g := by
  let t := C.det * D.det
  let f := ![t⁻¹ • xMatrix u c,A,C,D]
  have hf : factor f = 1 := by
    change ((t⁻¹ • xMatrix u c).det * A.det) * t = 1
    rw [det_smul,Fintype.card_fin,mul_assoc _ (xMatrix u c).det,hd]
    change (t⁻¹^2*t)*t = 1
    rw [mul_assoc,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  refine ⟨project ⟨f,hf⟩,⟨f,hf⟩,rfl,?_,t⁻¹,inv_ne_zero hn,rfl⟩
  have hu : pair C D * pair C D = t • (1 : Mat K) := by
    rw [← pair_mul,trace_zero_square C hc,trace_zero_square D hd',pair_smul,
      neg_mul_neg,pair_one]
  have hp : pair (t⁻¹ • xMatrix u c) A = t⁻¹ • pair (xMatrix u c) A := by
    simpa only [one_smul,mul_one] using pair_smul t⁻¹ 1 (xMatrix u c) A
  change pair (t⁻¹ • xMatrix u c) A * B * (pair C D)ᵀ = B
  rw [hp,Matrix.smul_mul,hm,Matrix.smul_mul,Matrix.mul_assoc,← transpose_mul,
    hu,transpose_smul,transpose_one,Matrix.mul_smul,mul_one,smul_smul,inv_mul_cancel₀ hn,
    one_smul]

theorem det_xMatrix (u c : K) : (xMatrix u c).det = -c := by
  simp [xMatrix,det_fin_two]
  ring

theorem standard_shift {a b r s u v : K}
    (hv : v^2 = -(u-r)*(u-s)*(u-(-r-s))) (ht : b = -2*v-a*u)
    (hs : u ≠ s) (hh : u ≠ -r-s) (hc : derivAt a r s u v ≠ 0) :
    ∃ g : G K, shiftAt (B0 a b r s) u (derivAt a r s u v) g := by
  have h₁ : (pencil a s u v).det = (u-s)*derivAt a r s u v := by
    simp [pencil,derivAt,det_fin_two]
    linear_combination -hv
  have h₂ : (pencil a (-r-s) u v).det = (u-(-r-s))*derivAt a r s u v := by
    simp [pencil,derivAt,det_fin_two]
    linear_combination -hv
  apply lift_shift (match_pencils hv ht)
  · rw [h₁,h₂,det_xMatrix]
    simp [alternate,det_fin_two,derivAt]
    linear_combination -(3*u^2-r^2-r*s-s^2-a*v) * (2*u+r) * hv
  · rw [h₁,h₂]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs) hc) (mul_ne_zero (sub_ne_zero.mpr hh) hc)
  · simp [pencil]
  · simp [pencil]

end TwoMarked.Orbit
