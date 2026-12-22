import IncidenceGramCountPlane

/-!
# A family of affine conics with a single exceptional parameter

Fix θ = zᵢ, with d = uᵢ nonzero. Replace the row by d z − θ u.
This shift leaves the quadratic part unchanged. As a result all six
coefficients except the constant term are independent of θ, and the
constant term has nonzero slope. The integer coordinates of the
transformed row lie in two translates of an arithmetic progression.
-/

noncomputable section
namespace TwoMarked.Incidence.Gram.Frame

variable {A : Frame}

def Solves (A : Frame) (z : Row) := A.C z = A.k ∧ A.D z z + A.E z + A.f = 0

namespace Chart
variable (s : A.Chart)

def T : Row := (s.d * A.k) • e s.p
def slot (i : Fin 4) (θ x : ℤ) := s.d * x - θ * A.u i
def coords (z : Row) : ℤ × ℤ :=
  (s.slot s.j (z s.i) (z s.j),s.slot s.k (z s.i) (z s.k))

def point (x y : ℤ) : Row := s.T + x • s.P + y • s.Q
def lin (V : Row) : ℤ := 2 * A.D s.T V + (s.c*s.d) * A.E V
def const (θ : ℤ) : ℤ := A.D s.T s.T + (s.c*s.d) * A.E s.T +
  (s.c*s.d)^2 * A.f + s.c^2*s.d*θ * A.E A.u
def val (θ x y : ℤ) : ℤ := s.a*x^2 + 2*s.b*x*y + s.g*y^2 +
  s.lin s.P*x + s.lin s.Q*y + s.const θ
def crit (θ : ℤ) : ℤ := 4*(s.a*s.g-s.b^2)*s.const θ - s.g*(s.lin s.P)^2 +
  2*s.b*s.lin s.P*s.lin s.Q - s.a*(s.lin s.Q)^2

theorem crit_injective : Function.Injective s.crit := by
  intro θ φ h
  have h₀ : 4*(s.a*s.g-s.b^2)*s.c^2*s.d*A.E A.u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) s.nondegenerate)
      (pow_ne_zero 2 s.cp)) s.ui) A.Eu
  apply mul_left_cancel₀ h₀
  unfold crit const at h
  linear_combination h

theorem reconstruct {z : Row} (hz : A.C z = A.k) :
    s.point (s.coords z).1 (s.coords z).2 = (s.c*s.d) • z - (s.c*z s.i) • A.u := by
  let v : Row := s.d • z - z s.i • A.u
  have hv : v s.i = 0 := by
    simp only [v,d,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hc : A.C v = s.d * A.k := by
    simp only [v,map_sub,map_smul,hz,A.Cu,smul_eq_mul,mul_zero,sub_zero]
  have he := s.expand v hv
  rw [hc] at he
  have hs : s.c • v = (s.c*s.d) • z - (s.c*z s.i) • A.u := by
    rw [show v = _ from rfl,smul_sub,← mul_smul,← mul_smul]
  rw [← hs,he]
  rfl

theorem coords_inj {z w : Row} (hz : A.C z = A.k) (hw : A.C w = A.k)
    (h : z s.i = w s.i) (hc : s.coords z = s.coords w) : z = w := by
  have he := s.reconstruct hz
  rw [hc,s.reconstruct hw,h,sub_left_inj] at he
  exact (smul_right_injective _ (mul_ne_zero s.cp s.ui)) he.symm

theorem val_eq (θ x y : ℤ) :
    s.val θ x y = A.D (s.point x y) (s.point x y) +
      (s.c*s.d) * A.E (s.point x y) +
      (s.c*s.d)^2 * A.f + s.c^2*s.d*θ * A.E A.u := by
  simp only [val,a,b,g,lin,const,point,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,A.symm s.Q s.P,
    A.symm s.P s.T,A.symm s.Q s.T]
  ring

theorem val_zero {z : Row} (hz : A.Solves z) :
    s.val (z s.i) (s.coords z).1 (s.coords z).2 = 0 := by
  rw [val_eq, reconstruct s hz.1]
  have hr : A.D z A.u = 0 := (A.symm z _).trans (A.Du _)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,A.Du,hr]
  linear_combination (s.c*s.d)^2 * hz.2

end Chart
end TwoMarked.Incidence.Gram.Frame

