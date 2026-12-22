import QuarticTensorSlice

/-!
# Binary quartic from a pencil of determinant quadratics

Using values at (1,0), (1,1), (0,1) for polarization keeps every
coefficient integral, including at 2. The covariance identity holds
even before restricting to the determinant-product-one group.
-/

noncomputable section
namespace TwoMarked.QuarticGap

open Orbit Matrix

variable {K : Type} [CommRing K]

def qdisc (q : Quad K) : K := q.b ^ 2 - 4 * q.a * q.c

/-- Take the discriminant of A·U² + B·UV + C·V², where A, B, C
are binary quadratics in X, Y. -/
def discrQuad (A B C : Quad K) : Q K :=
  ⟨B.a^2 - 4*A.a*C.a,
   2*B.a*B.b - 4*(A.a*C.b + A.b*C.a),
   B.b^2 + 2*B.a*B.c - 4*(A.a*C.c + A.b*C.b + A.c*C.a),
   2*B.b*B.c - 4*(A.b*C.c + A.c*C.b),
   B.c^2 - 4*A.c*C.c⟩

theorem eval_discrQuad (A B C : Quad K) (x y : K) :
    eval (discrQuad A B C) x y = qeval B x y ^ 2 - 4 * qeval A x y * qeval C x y := by
  simp only [eval, discrQuad, qeval]
  ring

def qmid (A M C : Quad K) : Quad K :=
  ⟨M.a - A.a - C.a, M.b - A.b - C.b, M.c - A.c - C.c⟩

theorem eval_qmid (A M C : Quad K) (x y : K) :
    qeval (qmid A M C) x y = qeval M x y - qeval A x y - qeval C x y := by
  simp only [qmid, qeval]
  ring

def firstQuartic (B : Mat K) : Q K :=
  let A := leftQuad B 1 0
  let C := leftQuad B 0 1
  discrQuad A (qmid A (leftQuad B 1 1) C) C

theorem firstQuartic_eval (B : Mat K) (x y : K) :
    eval (firstQuartic B) x y = qdisc (rightQuad B x y) := by
  simp only [firstQuartic, eval_discrQuad, eval_qmid, leftQuad_eval]
  rfl

theorem qdisc_transform (q : Quad K) (r : Orbit.Small K) (c : K) :
    qdisc (quad fun u v => c * qeval q (sub₀ r u v) (sub₁ r u v)) =
      (c * r.det)^2 * qdisc q := by
  simp [quad, qdisc, qeval, sub₀, sub₁, Matrix.det_fin_two]
  ring

theorem firstQuartic_covariant (g : Fin 4 → Orbit.Small K) (B : Mat K) (x y : K) :
    eval (firstQuartic (transform g B)) x y =
      ((g 2).det * (g 3).det * (g 1).det)^2 *
        eval (firstQuartic B) (sub₀ (g 0) x y) (sub₁ (g 0) x y) := by
  have h : rightQuad (transform g B) x y =
      quad (fun u v => ((g 2).det*(g 3).det) *
        qeval (rightQuad B (sub₀ (g 0) x y) (sub₁ (g 0) x y))
          (sub₀ (g 1) u v) (sub₁ (g 1) u v)) := by
    unfold rightQuad
    congr 1
    funext u v
    rw [slice_det_transform]
    exact congrArg (((g 2).det * (g 3).det) * ·) (rightQuad_eval _ _ _ _ _).symm
  rw [firstQuartic_eval, h, qdisc_transform, firstQuartic_eval]

theorem transforms_firstQuartic (g : Fin 4 → Orbit.Small K) (B : Mat K) (hg : factor g = 1) :
    Transforms (g 0) (firstQuartic B) (firstQuartic (transform g B)) := by
  intro x y
  rw [firstQuartic_covariant, ← mul_assoc, ← mul_pow]
  have he : (g 0).det * ((g 2).det * (g 3).det * (g 1).det) = 1 := by
    rw [← hg, factor]
    ring
  rw [he, one_pow, one_mul]
  rfl

end TwoMarked.QuarticGap

