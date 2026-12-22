import NodalLiftNewton
import GlueLocal

/-! # Lifting the coordinate systems of a singular flag

Lift each unimodular change of basis from the residue field. Its determinant
can be restored to one by scaling its second row by a unit congruent to one.
Then the Hensel translation leaves the reduced tensor unchanged. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit SingularFlags Matrix

variable {p : ℕ} [Fact p.Prime]

theorem lift_SL₂ (g : Orbit.Small (ZMod p)) (hg : g.det = 1) :
    ∃ u : Orbit.Small ℤ_[p], u.det = 1 ∧ PadicInt.toZMod.mapMatrix u = g := by
  let m : Orbit.Small ℤ_[p] := Matrix.of fun i j => ((g i j).val : ℤ_[p])
  have hm : PadicInt.toZMod.mapMatrix m = g := by
    ext i j
    simp [m]
  have hd : PadicInt.toZMod m.det = 1 := by rw [RingHom.map_det, hm, hg]
  obtain ⟨z,hz⟩ := ((red_unit m.det).mp (by rw [hd]; exact one_ne_zero)).exists_right_inv
  have hz' : PadicInt.toZMod z = 1 := by
    have h := congrArg PadicInt.toZMod hz
    rwa [map_mul, hd, one_mul, map_one] at h
  let d : Orbit.Small ℤ_[p] := !![1,0;0,z]
  have hdet : d.det = z := by simp [d, Matrix.det_fin_two]
  have hred : PadicInt.toZMod.mapMatrix d = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, hz']
  exact ⟨d*m, by rw [Matrix.det_mul, hdet, mul_comm, hz], by rw [map_mul, hred, one_mul, hm]⟩

theorem lift_changes (g : Fin 4 → Orbit.Small (ZMod p)) (hg : ∀ i, (g i).det = 1) :
    ∃ u : G' ℤ_[p], (G'.map PadicInt.toZMod u).val = g := by
  choose m hd hm using fun i => lift_SL₂ (g i) (hg i)
  refine ⟨⟨m, by simp [factor, hd]⟩, ?_⟩
  funext i
  exact hm i

theorem integral_change (g : G' ℤ_[p]) :
    G'.map (algebraMap ℤ_[p] ℚ_[p]) g ∈ Glue.integral p := by
  rw [Glue.mem_integral]
  intro i
  rw [G'.val_map]
  refine ⟨fun j k => (g.val i j k).property, ?_⟩
  rw [← RingHom.map_det]
  exact PadicInt.isUnit_iff.mp (g.isUnit_det i)

/-- Align the four residue lines and then solve the four polar equations.
This step requires only the singular flag and invertible Hessian. -/
theorem align (B : Mat ℤ_[p]) (g : Fin 4 → Orbit.Small (ZMod p)) (hg : ∀ i, (g i).det = 1)
    (hc : Centered (transform g (PadicInt.toZMod.mapMatrix B)))
    (hh : (hessian (transform g (PadicInt.toZMod.mapMatrix B))).det ≠ 0) :
    ∃ u : G' ℤ_[p], singles (u • B) = 0 ∧
      PadicInt.toZMod.mapMatrix (u • B) = transform g (PadicInt.toZMod.mapMatrix B) := by
  obtain ⟨u, hu⟩ := lift_changes g hg
  have he : PadicInt.toZMod.mapMatrix (u • B) = transform g (PadicInt.toZMod.mapMatrix B) := by
    rw [G'.map_smul, G'.smul_def, hu]
  rw [← he] at hc hh
  obtain ⟨w, hw, hw'⟩ := center hc hh
  exact ⟨w*u, by rw [mul_smul, hw], by rw [mul_smul, hw', he]⟩

end TwoMarked.NodalLift
