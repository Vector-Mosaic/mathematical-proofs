import SingularFlagsCenter
import SingularFlagsCoordinates

/-! A common alignment forces the differential to be supported only at the
constant coefficient. Each quartic cuts the support in half. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap Polynomial

variable {K : Type} [Field K]

def line (B D : Mat K) : Mat K[X] :=
  Polynomial.C.mapMatrix B + (Polynomial.X : K[X]) • Polynomial.C.mapMatrix D

@[simp] theorem line_eval (B D : Mat K) : (evalRingHom (0:K)).mapMatrix (line B D) = B := by
  ext j k
  simp [line]

theorem tangent_aligned {B : Mat K} (h : Aligned B) (D : Mat K) (i : Fin 4) :
    tangent B D =
      -4 * ((quarticOf (line B D) i).a.derivative.eval 0) * (quarticOf B i).c^3 *
        ((quarticOf B i).d^2 - 4*(quarticOf B i).c*(quarticOf B i).e) := by
  have e : (quarticOf (line B D) i).map (evalRingHom 0) = quarticOf B i := by
    rw [map_quarticOf, line_eval]
  have hp := congrArg Q.a e
  have hq := congrArg Q.b e
  rw [(h i).1] at hp
  rw [(h i).2] at hq
  rw [tangent_eq]
  change (delta (line B D)).derivative.eval 0 = _
  rw [← disc_eq _ i, disc_derivative (f := quarticOf (line B D) i) hp hq]
  have hc : (quarticOf (line B D) i).c.eval 0 = (quarticOf B i).c := congrArg Q.c e
  have hd : (quarticOf (line B D) i).d.eval 0 = (quarticOf B i).d := congrArg Q.d e
  have he : (quarticOf (line B D) i).e.eval 0 = (quarticOf B i).e := congrArg Q.e e
  rw [hc, hd, he]

theorem orient_line (B D : Mat K) (i : Fin 4) :
    orient (line B D) i = line (orient B i) (orient D i) := by
  fin_cases i <;> rfl

theorem first_depends_on_slice {R : Type} [CommRing R] {B D : Mat R}
    (h₀ : ∀ k, B 0 k = D 0 k) (h₁ : ∀ k, B 1 k = D 1 k) :
    (firstQuartic B).a = (firstQuartic D).a := by
  simp [firstQuartic, discrQuad, qmid, leftQuad, quad, slice, unrow,
    vecMul, dotProduct, Fin.sum_univ_four, QuarticGap.row, coord, Matrix.det_fin_two, h₀, h₁]

theorem slice_congr {B D E : Mat K} (h : Aligned B) (i : Fin 4)
    (h₀ : ∀ k, orient D i 0 k = orient E i 0 k)
    (h₁ : ∀ k, orient D i 1 k = orient E i 1 k) :
    tangent B D = tangent B E := by
  have hp : (quarticOf (line B D) i).a = (quarticOf (line B E) i).a := by
    rw [quarticOf, quarticOf, orient_line, orient_line]
    apply first_depends_on_slice <;> intro k <;> simp [line,h₀,h₁]
  rw [tangent_aligned h D i, tangent_aligned h E i, hp]

/-- Intersecting the four first slices leaves a single coefficient. -/
theorem supported {B D E : Mat K} (h : Aligned B) (he : D 0 0 = E 0 0) :
    tangent B D = tangent B E := by
  let F : Mat K := Matrix.of fun i j => if i = 0 ∨ i = 1 then D i j else E i j
  let G : Mat K := Matrix.of fun i j => if i = 0 then D i j else E i j
  let H : Mat K := Matrix.of fun i j => if i = 0 ∧ (j = 0 ∨ j = 1) then D i j else E i j
  calc
    _ = tangent B F := by apply slice_congr h 0 <;> intro k <;> rfl
    _ = tangent B G := by apply slice_congr h 1 <;> intro k <;> rfl
    _ = tangent B H := by
      apply slice_congr h 2 <;> intro k <;> fin_cases k <;> rfl
    _ = tangent B E := by
      apply slice_congr h 3 <;> intro k <;> fin_cases k <;> first | rfl | exact he

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.supported
