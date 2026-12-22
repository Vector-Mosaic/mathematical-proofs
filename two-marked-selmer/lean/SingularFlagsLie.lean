import SingularFlagsChange

/-! Infinitesimal orbit directions annihilate the discriminant at a zero.
Testing four shears and a dilation recovers exactly the five incidence equations. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap Polynomial

variable {K : Type} [Field K]

theorem velocity {B : Mat K} (h : Aligned B) (hs : Smooth B) {M : Mat K[X]}
    (he : (evalRingHom (0:K)).mapMatrix M = B) (hd : delta M = 0) :
    (M 0 0).derivative.eval 0 = 0 := by
  let D : Mat K := M.map fun P => P.derivative.eval 0
  have hj : (firstJet K).mapMatrix M = jet B D := by
    rw [← he]
    rfl
  have ht : tangent B D = 0 := by
    rw [tangent, ← hj, ← map_delta, hd, map_zero]
    rfl
  rw [tangent_supported h] at ht
  exact (mul_eq_zero.mp ht).resolve_right (constant_nonzero h hs)

theorem orbit_velocity {B : Mat K} (h : Aligned B) (hs : Smooth B)
    (g : Fin 4 → Orbit.Small K[X])
    (hg : ∀ i, (evalRingHom (0:K)).mapMatrix (g i) = 1) :
    (transform g (Polynomial.C.mapMatrix B) 0 0).derivative.eval 0 = 0 := by
  apply velocity h hs
  · rw [map_transform, show (fun i => (evalRingHom (0:K)).mapMatrix (g i)) = 1 by
      exact funext hg, transform_one]
    ext i j
    simp
  · rw [delta_transform, ← map_delta, hs.1, map_zero, mul_zero]

set_option maxHeartbeats 1500000 in
theorem centered_of_aligned {B : Mat K} (h : Aligned B) (hs : Smooth B) : Centered B := by
  let U : Orbit.Small K[X] := !![1,X;0,1]
  let T : Orbit.Small K[X] := !![1+X,0;0,1]
  have hu : (evalRingHom (0:K)).mapMatrix U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
  have ht : (evalRingHom (0:K)).mapMatrix T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have h0 := orbit_velocity h hs ![T,1,1,1] (by intro i; fin_cases i <;> simp [ht])
  have h1 := orbit_velocity h hs ![U,1,1,1] (by intro i; fin_cases i <;> simp [hu])
  have h2 := orbit_velocity h hs ![1,U,1,1] (by intro i; fin_cases i <;> simp [hu])
  have h3 := orbit_velocity h hs ![1,1,U,1] (by intro i; fin_cases i <;> simp [hu])
  have h4 := orbit_velocity h hs ![1,1,1,U] (by intro i; fin_cases i <;> simp [hu])
  simp [transform, Matrix.mul_apply, Fin.sum_univ_four, pair, hi, lo, Matrix.one_apply, U, T,
    derivative_mul] at h0 h1 h2 h3 h4
  exact ⟨h0,h1,h2,h3,h4⟩

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.centered_of_aligned
