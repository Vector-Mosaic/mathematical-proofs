import GQTerm
import GQProduct

/-!
# Period of a reflected coefficient

The conductor in the root number divides the original fixed modulus.
For the Euler product it suffices to know the Jacobi values at the
individual prime divisors of the omitted modulus.
-/
noncomputable section
namespace PrimeTwists.Moment

variable {M j k r l : ℕ} (ψ : DirichletCharacter ℂ M)

private theorem twist_neg_one [NeZero k] (ho : Odd k) (hs : Squarefree k) :
    primitiveTwist ψ k (-1) =
      ψ.primitiveCharacter (-1) * (if k % 4 = 1 then 1 else -1) := by
  rw [primitiveTwist, twistCharacter, MulChar.mul_apply,
    DirichletCharacter.changeLevel_apply_neg_one, DirichletCharacter.changeLevel_apply_neg_one]
  have h : jacobiCharacter k (-1) = jacobiValue k (-1) := by
    rw [← ZMod.natCast_zmod_val (-1 : ZMod k), jacobiCharacter_apply hs, jacobiValue_natCast]
  rw [h, jacobiValue_neg_one ho]

theorem odd_of_coprime_phase (h8 : 8 ∣ M) (hc : (k*r).Coprime M) : Odd k :=
  Nat.coprime_two_right.mp ((Nat.coprime_mul_iff_left.mp hc).1.of_dvd_right
    ((show 2 ∣ 8 by decide).trans h8))

variable [NeZero ψ.conductor] [NeZero j] [NeZero k]

theorem phase_eq_of_modEq (h8 : 8 ∣ M) (hs : Squarefree j) (ht : Squarefree k)
    (hc : (j*r).Coprime M) (hd : (k*r).Coprime M)
    (he : j ≡ k [MOD 8*M*r*l]) (w : ℂ) :
    phase ψ j r l w = phase ψ k r l w := by
  have ho := odd_of_coprime_phase h8 hc
  have hp := odd_of_coprime_phase h8 hd
  have hcut (a : ℕ) (ha : a ∣ M*r*l) : j ≡ k [MOD 4*a] := by
    apply he.of_dvd
    exact (mul_dvd_mul_left 4 ha).trans ⟨2, by ring⟩
  have h4 : j % 4 = k % 4 := he.of_dvd ⟨2*M*r*l, by ring⟩
  have hpar : (primitiveTwist ψ j).Even = (primitiveTwist ψ k).Even := by
    rw [DirichletCharacter.Even, DirichletCharacter.Even, twist_neg_one ψ ho hs,
      twist_neg_one ψ hp ht, h4]
  have hm : ψ.conductor ∣ M*r*l :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ψ.conductor_dvd_level r) l
  have hr : (primitiveTwist ψ j).rootNumber = (primitiveTwist ψ k).rootNumber := by
    rw [jacobi_product_rootNumber_residue ψ.primitiveCharacter (primitiveTwist ψ j)
      (primitiveTwist_apply ψ hs)
      ((Nat.coprime_mul_iff_left.mp hc).1.symm.of_dvd_left ψ.conductor_dvd_level)
      ho hs (hcut _ hm), jacobi_product_rootNumber ψ.primitiveCharacter (primitiveTwist ψ k)
      (primitiveTwist_apply ψ ht)
      ((Nat.coprime_mul_iff_left.mp hd).1.symm.of_dvd_left ψ.conductor_dvd_level) hp ht]
  have hsym (a : ℕ) (ha : a ∣ M*r*l) : jacobiSym (a : ℤ) j = jacobiSym (a : ℤ) k := by
    rw [jacobiSym.mod_right' a ho, jacobiSym.mod_right' a hp,
      show j % (4*a) = k % (4*a) from hcut _ ha]
  have hu : trim (primitiveTwist ψ j) (M*r) w = trim (primitiveTwist ψ k) (M*r) w := by
    apply Finset.prod_congr rfl
    intro p hp'
    rw [primitiveTwist_apply ψ hs, primitiveTwist_apply ψ ht,
      hsym _ (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp') l)]
  unfold phase
  dsimp only
  rw [hpar, hr, primitiveTwist_inv_apply ψ hs, primitiveTwist_inv_apply ψ ht,
    hsym l (dvd_mul_left _ _), hu]

#print axioms phase_eq_of_modEq

end PrimeTwists.Moment
