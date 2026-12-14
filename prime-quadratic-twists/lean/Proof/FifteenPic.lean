import ClassSheet
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-!
# The ideal class of a prime above two at discriminant −15

The primitive reduced forms of discriminant −15 give two ideal classes.
The norm form x² + xy + 4y² cannot represent 2 or −2, so every integral
ideal of norm two represents the nontrivial class.
-/

namespace PrimeTwists.Congruent
open Canonical Orientations TauCeti
open scoped NumberField

private theorem norm_ne_two (z : CMOrder 4) : z.norm.natAbs ≠ 2 := by
  intro hn
  have he := order_norm_identity z
  have hi : z.im = 0 := by
    by_contra h
    have hp := sq_pos_of_ne_zero h
    have hq := sq_nonneg (2 * z.re + z.im)
    omega
  have hz : z.norm = z.re ^ 2 := by
    rw [hi] at he
    nlinarith
  rw [hz, Int.natAbs_pow] at hn
  exact Nat.prime_two.not_isSquare ⟨z.re.natAbs, by rw [← sq, hn]⟩

theorem pic15 (F : Domain) (hd : NumberField.discr F.K = -15)
    (I : F.A) (hI : Ideal.absNorm I.val = 2) :
    Fintype.card F.Pic = 2 ∧ ClassGroup.mk0 I ≠ 1 := by
  constructor
  · change NumberField.classNumber F.K = 2
    rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq
      F.dim (n := 15) (by simpa using hd)]
    decide +kernel
  · intro hi
    obtain ⟨x, hx⟩ := (ClassGroup.mk0_eq_one_iff I.property).mp hi
    let e : 𝓞 F.K ≃ₐ[ℤ] CMOrder 4 := by
      have h := F.order
      rw [hd] at h
      exact h
    obtain ⟨z, rfl⟩ := e.symm.surjective x
    rw [hx, Ideal.absNorm_span_singleton, Algebra.norm_eq_of_algEquiv,
      Algebra.norm_quadraticAlgebra_apply] at hI
    exact norm_ne_two z hI

#print axioms pic15

end PrimeTwists.Congruent
