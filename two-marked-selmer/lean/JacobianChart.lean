import OrbitBasic

/-!
# A special-linear chart of constant Haar density

Coordinates h,e,f give a=1+h and the matrix (a,ae; f,1/a+ef).
Right trivialization of the derivative in the three fixed Lie coordinates
has columns (1/a,0,f/a²), (-af,a²,-f²), (0,0,1/a).
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit
variable {K : Type} [Field K]

def chart (z : Fin 3 → K) : Orbit.Small K :=
  !![1+z 0,(1+z 0)*z 1; z 2,(1+z 0)⁻¹+z 1*z 2]

def unchart (g : Orbit.Small K) : Fin 3 → K := ![g 0 0 - 1, g 0 1 / g 0 0, g 1 0]

def frame (z : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  let a := 1+z 0
  let f := z 2
  !![a⁻¹,-a*f,0; 0,a^2,0; f/a^2,-f^2,a⁻¹]

theorem chart_det {z : Fin 3 → K} (hz : 1 + z 0 ≠ 0) : (chart z).det = 1 := by
  simp [chart,det_fin_two,mul_add,hz,mul_assoc]

theorem frame_det {z : Fin 3 → K} (hz : 1 + z 0 ≠ 0) : (frame z).det = 1 := by
  simp [frame,det_fin_three]
  field_simp

@[simp] theorem chart_zero : chart (0 : Fin 3 → K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chart]

theorem unchart_chart {z : Fin 3 → K} (h : 1 + z 0 ≠ 0) : unchart (chart z) = z := by
  ext i
  fin_cases i <;> simp [unchart,chart,h]

theorem chart_unchart {g : Orbit.Small K} (h : g 0 0 ≠ 0) (d : g.det = 1) :
    chart (unchart g) = g := by
  rw [Matrix.det_fin_two] at d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unchart,chart] <;> field_simp
  linear_combination -d

end TwoMarked.Jacobian
