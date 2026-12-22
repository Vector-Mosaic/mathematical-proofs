import QuarticGapBasic

/-!
# Contracting two slots of a four-tensor

The first two slots are the row index of the flattening. Contracting
them leaves a 2 × 2 matrix. This construction is equivariant for
arbitrary substitutions over a commutative ring. No inverse or
characteristic restriction is needed.
-/

noncomputable section
namespace TwoMarked.QuarticGap

open Orbit Matrix

variable {K : Type} [CommRing K]

def row (x y u v : K) : Fin 4 → K := ![x*u, x*v, y*u, y*v]

def unrow (w : Fin 4 → K) : Orbit.Small K :=
  Matrix.of fun i j => w (coord (i,j))

def slice (B : Mat K) (x y u v : K) : Orbit.Small K :=
  unrow (row x y u v ᵥ* B)

def sub₀ (M : Orbit.Small K) (x y : K) := M 0 0*x + M 1 0*y
def sub₁ (M : Orbit.Small K) (x y : K) := M 0 1*x + M 1 1*y

theorem row_pair (L R : Orbit.Small K) (x y u v : K) :
    row x y u v ᵥ* pair L R = row (sub₀ L x y) (sub₁ L x y) (sub₀ R u v) (sub₁ R u v) := by
  funext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, row, pair, hi, lo, sub₀, sub₁] <;>
    ring

theorem unrow_pair (L R : Orbit.Small K) (w : Fin 4 → K) :
    unrow (w ᵥ* (pair L R)ᵀ) = L * unrow w * Rᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unrow, coord, Matrix.vecMul, dotProduct, Fin.sum_univ_four, pair, hi, lo,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem slice_transform (g : Fin 4 → Orbit.Small K) (B : Mat K) (x y u v : K) :
    slice (transform g B) x y u v =
    g 2 * slice B (sub₀ (g 0) x y) (sub₁ (g 0) x y) (sub₀ (g 1) u v) (sub₁ (g 1) u v) *
      (g 3)ᵀ := by
  rw [slice, transform, ← vecMul_vecMul, ← vecMul_vecMul, row_pair, unrow_pair]
  rfl

theorem slice_det_transform (g : Fin 4 → Orbit.Small K) (B : Mat K) (x y u v : K) :
    (slice (transform g B) x y u v).det =
      ((g 2).det*(g 3).det) *
      (slice B (sub₀ (g 0) x y) (sub₁ (g 0) x y) (sub₀ (g 1) u v) (sub₁ (g 1) u v)).det := by
  rw [slice_transform, det_mul, det_mul, det_transpose]
  ring

/-- Interpolate a binary quadratic from its values at three directions. -/
structure Quad (K : Type) where
  a : K
  b : K
  c : K

def quad (f : K → K → K) : Quad K := ⟨f 1 0, f 1 1 - f 1 0 - f 0 1, f 0 1⟩

def qeval (q : Quad K) (x y : K) : K := q.a*x^2 + q.b*x*y + q.c*y^2

theorem quad_det (A B : Orbit.Small K) (x y : K) :
    qeval (quad fun u v => (u • A + v • B).det) x y = (x • A + y • B).det := by
  simp [quad, qeval, Matrix.det_fin_two]
  ring

theorem slice_lin_left (B : Mat K) (x y u v : K) :
    slice B x y u v = x • slice B 1 0 u v + y • slice B 0 1 u v := by
  ext i j
  simp [slice, unrow, Matrix.vecMul, dotProduct, Fin.sum_univ_four, row]
  ring

theorem slice_lin_right (B : Mat K) (x y u v : K) :
    slice B x y u v = u • slice B x y 1 0 + v • slice B x y 0 1 := by
  ext i j
  simp [slice, unrow, Matrix.vecMul, dotProduct, Fin.sum_univ_four, row]
  ring

def leftQuad (B : Mat K) (u v : K) : Quad K :=
  quad fun x y => (slice B x y u v).det

def rightQuad (B : Mat K) (x y : K) : Quad K :=
  quad fun u v => (slice B x y u v).det

theorem leftQuad_eval (B : Mat K) (x y u v : K) :
    qeval (leftQuad B u v) x y = (slice B x y u v).det := by
  unfold leftQuad
  rw [show (fun a b => (slice B a b u v).det) =
    (fun a b => (a • slice B 1 0 u v + b • slice B 0 1 u v).det) from
    funext fun a => funext fun b => congrArg Matrix.det (slice_lin_left B a b u v)]
  rw [quad_det, ← slice_lin_left]

theorem rightQuad_eval (B : Mat K) (x y u v : K) :
    qeval (rightQuad B x y) u v = (slice B x y u v).det := by
  unfold rightQuad
  rw [show (fun a b => (slice B x y a b).det) =
    (fun a b => (a • slice B x y 1 0 + b • slice B x y 0 1).det) from
    funext fun a => funext fun b => congrArg Matrix.det (slice_lin_right B x y a b)]
  rw [quad_det, ← slice_lin_right]

end TwoMarked.QuarticGap

