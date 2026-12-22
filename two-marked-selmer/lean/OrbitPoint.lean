import OrbitGeometric

/-! Explicit translation matrices on the four projective lines.
For a nonzero 2-torsion point (u,v), the first line carries the involution
X ↦ u + c/(X-u), with c the derivative of the completed square cubic at u.
The other lines use the pencils through the three marked points. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

/-- c = g'(u), with 2v+au+b=0. -/
def derivAt (a r s u v : K) : K := 3*u^2 - r^2-r*s-s^2-a*v

def xMatrix (u c : K) : Small K := !![-u,c-u^2;1,u]

def pencil (a t u v : K) : Small K := !![v,u-t;a*v-(2*u+t)*(u-t),-v]

/-- An alternate chart in the first pencil allows v=0 and u=r. -/
def alternate (a r s u v : K) : Small K :=
  let e := (u-s)*(u-(-r-s))
  !![e,-v; a*e+(2*u+r)*v,-e]

theorem pair_formula (A C : Small K) : pair A C =
    !![A 0 0*C 0 0,A 0 0*C 0 1,A 0 1*C 0 0,A 0 1*C 0 1;
       A 0 0*C 1 0,A 0 0*C 1 1,A 0 1*C 1 0,A 0 1*C 1 1;
       A 1 0*C 0 0,A 1 0*C 0 1,A 1 1*C 0 0,A 1 1*C 0 1;
       A 1 0*C 1 0,A 1 0*C 1 1,A 1 1*C 1 0,A 1 1*C 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 15000000 in
theorem match_pencils {a b r s u v : K}
    (hv : v^2 = -(u-r)*(u-s)*(u-(-r-s))) (ht : b = -2*v-a*u) :
    pair (xMatrix u (derivAt a r s u v)) (alternate a r s u v) * B0 a b r s =
    B0 a b r s * (pair (pencil a s u v) (pencil a (-r-s) u v))ᵀ := by
  have hv3 : v^3 = v * (-(u-r)*(u-s)*(u-(-r-s))) := by rw [← hv]; ring
  subst b
  rw [pair_formula,pair_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, xMatrix,alternate,
      derivAt,pencil,B0] <;> ring_nf <;> simp only [hv,hv3]
  all_goals ring

end TwoMarked.Orbit
