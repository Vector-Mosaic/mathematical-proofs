import ECBase
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.LocalRing

/-!
# A cyclic image over a residue ring

A unit trace gives a vector in the image whose coordinates generate
the unit ideal. The choice of diagonal entry can vary among prime powers.
The determinant condition then puts every image vector on this line.
-/

namespace PrimeTwists.Elliptic

open Matrix

private theorem unit_pairing {n : ℕ} [NeZero n] (a b c d : ZMod n) (ht : IsUnit (a + d)) :
    ∃ u v r s : ZMod n, r * (a * u + b * v) + s * (c * u + d * v) = 1 := by
  let e := ZMod.equivPi n (NeZero.ne n)
  have per (p : n.primeFactors) :
      ∃ u v r s : ZMod (p.val ^ n.factorization p),
        r * (e a p * u + e b p * v) + s * (e c p * u + e d p * v) = 1 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have : Fact p.val.Prime := ⟨hp⟩
    have : NeZero (n.factorization p) :=
      ⟨(hp.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors p.property)).ne'⟩
    have hu : IsUnit (e a p + e d p) := by
      have h := (ht.map e).map (Pi.evalRingHom _ p)
      simpa using h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with ha | hd
    · exact ⟨1, 0, (e a p)⁻¹, 0, by simp [ZMod.inv_mul_of_unit _ ha]⟩
    · exact ⟨0, 1, 0, (e d p)⁻¹, by simp [ZMod.inv_mul_of_unit _ hd]⟩
  choose u v r s hs using per
  refine ⟨e.symm u, e.symm v, e.symm r, e.symm s, e.injective ?_⟩
  simp only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply]
  funext p
  exact hs p

/-- A singular two-by-two matrix of unit trace modulo `n` has cyclic image of order `n`. -/
theorem cyclic_image {n : ℕ} [NeZero n] (A : Matrix (Fin 2) (Fin 2) (ZMod n))
    (ht : IsUnit A.trace) (hd : A.det = 0) :
    ∃ x : Fin 2 → ZMod n, addOrderOf (A *ᵥ x) = n ∧ ∀ y, ∃ k : ℤ, A *ᵥ y = k • (A *ᵥ x) := by
  rw [Matrix.trace_fin_two] at ht
  obtain ⟨u, v, r, s, hrs⟩ := unit_pairing (A 0 0) (A 0 1) (A 1 0) (A 1 1) ht
  let x := ![u, v]
  let z := A *ᵥ x
  have hz : r * z 0 + s * z 1 = 1 := by
    simpa [z, x, mulVec, dotProduct, Fin.sum_univ_two] using hrs
  refine ⟨x, ?_, fun y => ?_⟩
  · let l : (Fin 2 → ZMod n) →+ ZMod n :=
      { toFun := fun w => r * w 0 + s * w 1
        map_zero' := by simp
        map_add' := by intros; simp [mul_add]; ring }
    apply Nat.dvd_antisymm
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ZModModule.char_nsmul_eq_zero n z)
    · have hl : l z = 1 := hz
      have hn := addOrderOf_map_dvd l z
      rwa [hl, ZMod.addOrderOf_one] at hn
  · let w := A *ᵥ y
    have hw : w 0 * z 1 - w 1 * z 0 = 0 := calc
      _ = A.det * (y 0 * x 1 - y 1 * x 0) := by
        simp only [w, z, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
        ring
      _ = 0 := by rw [hd, zero_mul]
    let t := r * w 0 + s * w 1
    refine ⟨(t.val : ℤ), ?_⟩
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]
    change w = t • z
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    dsimp only [t]
    fin_cases i
    · change w 0 = (r * w 0 + s * w 1) * z 0
      linear_combination s * hw - w 0 * hz
    · change w 1 = (r * w 0 + s * w 1) * z 1
      linear_combination -r * hw - w 1 * hz

end PrimeTwists.Elliptic
