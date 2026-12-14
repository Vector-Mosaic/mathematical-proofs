import TwoImages
import Three

/-!
# Prime twists of the congruent number curve
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

open Canonical Varying ComplexAdic

theorem initial : HeegnerPair (conductor E) (-3) 5 := by
  rw [conductor_eq]
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide : (-3 : ℤ).natAbs.Prime)).squarefree
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide : (5 : ℤ).natAbs.Prime)).squarefree
  · intro q hq h
    have he : q = 2 := by
      have hn : q ∈ ({2} : Finset ℕ) := by
        rw [show ({2} : Finset ℕ) = Nat.primeFactors 32 by decide +kernel]
        exact hq
      simpa using hn
    subst q
    norm_num

theorem positive_five (hnf : NewformInput embedding) :
    ChebotarevClass fun p => p % 8 = 5 ∧ ∃ hp : p.Prime,
      0 < (E.primeTwist p hp).rank ∧ 0 < (E.negPrimeTwist p hp).rank := by
  obtain ⟨S⟩ := exists_sheet initial
  have hn : (conductor E).primeFactors ⊆ Nat.primeFactors 8 := by rw [conductor_eq]; decide +kernel
  obtain ⟨he,hy⟩ : ∃ S' : Sheet E (-3) (((1 : ℤˣ) : ℤ) * (↑(5 : ℕ) : ℤ)),
      addOrderOf (S'.project parametrization.system) = 0 := by
    rw [Units.val_one,one_mul,Nat.cast_ofNat]
    exact ⟨S,seed_projection S⟩
  have cm := parametrization.specialize
  have H := from_projection (B := E) (D := -3) (ε := 1) (m₀ := 5) (M := 8) hnf
    cm.cm.split cm.cm.reduction (by decide) (by decide) hn (by decide) he hy
  apply H.mono
  rintro p hp ⟨_,hl,hd,hr⟩
  have h8 : p % 8 = 5 := by
    have h8 := hl.1
    unfold Int.ModEq at h8
    omega
  refine ⟨h8,hp,?_⟩
  rw [twist_sign]
  suffices 0 < (E.primeTwist p hp).rank from ⟨this,this⟩
  simpa [ShortCurve.primeTwist] using hr

theorem signed (hnf : NewformInput embedding) : SignedSilverman E := by
  constructor
  · apply zero_proportion.mono
    rintro p hp ⟨_,h⟩
    exact ⟨hp, Or.inl (by simpa using h)⟩
  · apply (positive_five hnf).proportion.mono
    rintro p hp ⟨_,_,h,_⟩
    exact ⟨hp,Or.inl h⟩

#print axioms positive_five
#print axioms signed

end PrimeTwists.Congruent
