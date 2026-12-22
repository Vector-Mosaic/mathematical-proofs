import GlueIndex
import NodalLiftMove
import GlueInvariant
import TransferencePair

/-! # Realizing the local diagonal move with four index-p determinants

Give the four local row lattices after the move global bases with
determinant p. The tensor transformed by these bases is divisible by p²
at the marked place, and division by p² preserves integrality elsewhere.
-/

open Matrix TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue

theorem raw_smul {K : Type} [CommRing K] (v : Fin 4 → Orbit.Small K) (s : K) (B : Mat K) :
    transform v (s • B) = s • transform v B := by
  rw [transform, transform, Matrix.mul_smul, Matrix.smul_mul]

theorem raw_integral {p : ℕ} [Fact p.Prime] (v : Fin 4 → Orbit.Small ℚ_[p])
    (hv : ∀ i, LocalUnit (v i)) {B : Mat ℚ_[p]} (hB : LocalLift.integral B) :
    LocalLift.integral (transform v B) := by
  rw [transform]
  exact mat_mul_integral (mat_mul_integral (pair_integral (hv 0) (hv 1)) hB)
    fun i j => pair_integral (hv 2) (hv 3) j i

theorem move_smul_raw {F : Type} [Field F] (t : F) (ht : t ≠ 0)
    (u : G' F) (B : Mat F) :
    NodalLift.move t ht • (u • B) =
      (t^2)⁻¹ • transform (fun i => NodalLift.diag t * u.val i) B := by
  let c : Fin 4 → F := ![(t^2)⁻¹, 1, 1, 1]
  have he : (NodalLift.move t ht).val = (fun i => c i • NodalLift.diag t) := by
    funext i
    fin_cases i <;> simp [NodalLift.move_val, c]
  have hc : ∏ i, c i = (t^2)⁻¹ := by simp [Fin.prod_univ_four, c]
  rw [G'.smul_def, he, transform_smul, hc, G'.smul_def, ← transform_mul]
  rfl

theorem lift_diag (p : Nat.Primes) (m : Orbit.Small (Local p)) (hm : LocalUnit m) :
    ∃ M : Orbit.Small ℤ, M.det = p.val ∧ ∃ v : Orbit.Small (Local p), LocalUnit v ∧
      (Int.castRingHom (Local p)).mapMatrix M = v * (NodalLift.diag (p.val : Local p) * m) := by
  let a := NodalLift.diag (p.val : Local p) * m
  have hdet : ‖a.det‖ = ‖(p.val : Local p)‖ := by
    rw [show a = NodalLift.diag (p.val : Local p) * m from rfl,det_mul,norm_mul,hm.2]
    simp [NodalLift.diag,Matrix.det_fin_two]
  have hI (i j) : ‖a i j‖ ≤ 1 := by
    change ‖(NodalLift.diag (p.val : Local p) * m) i j‖ ≤ 1
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i
    · simpa [NodalLift.diag] using hm.1 0 j
    · simpa [NodalLift.diag] using
        LocalLift.mul_le (Padic.norm_p_lt_one (p := p.val)).le (hm.1 1 j)
  have hn : a.det ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hdet]
    exact norm_ne_zero_iff.mpr (by exact_mod_cast p.property.ne_zero)
  obtain ⟨M,hM,hv⟩ := lift_index p a hI hdet
  exact ⟨M,hM,_,hv,by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hn.isUnit, Matrix.mul_one]⟩

theorem lift_move (p : Nat.Primes) (B : Mat (Local p)) (u : G' (Local p))
    (hu : u ∈ integral p.val) (hp : (p.val : Local p) ≠ 0)
    (h : LocalLift.integral (NodalLift.move (p.val : Local p) hp • (u • B))) :
    ∃ M : Fin 4 → Orbit.Small ℤ, (∀ i, (M i).det = p.val) ∧
      LocalLift.integral (((p.val : Local p)^2)⁻¹ •
        transform (fun i => (Int.castRingHom (Local p)).mapMatrix (M i)) B) := by
  choose M hM v hv he using fun i => lift_diag p (u.val i) (mem_integral.mp hu i)
  refine ⟨M,hM,?_⟩
  simp_rw [he]
  have h' := raw_integral v hv h
  rw [move_smul_raw, raw_smul, ← transform_mul] at h'
  exact h'

end TwoMarked.Glue

