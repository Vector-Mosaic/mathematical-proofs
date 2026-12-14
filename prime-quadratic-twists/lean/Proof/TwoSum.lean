import TwoCycle

/-!
# Evaluating the class sum at discriminant −15
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

open Canonical
open scoped NumberField

private theorem two_elements {G : Type} [Fintype G] [Group G] [DecidableEq G]
    (h : Fintype.card G = 2) (i : G) (hi : i ≠ 1) :
    i * i = 1 ∧ (Finset.univ : Finset G) = {1,i} := by
  have he : ({1,i} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [h, Finset.card_pair hi.symm]
  refine ⟨?_,he.symm⟩
  have ha : i*i ∈ ({1,i} : Finset G) := he.symm ▸ Finset.mem_univ _
  exact (Finset.mem_insert.mp ha).resolve_right fun hh =>
    hi (mul_right_cancel (show i*i = 1*i by rw [Finset.mem_singleton.mp hh,one_mul]))

/-- Pair the two classes using the prime above 2 cut out by the level
character. The genus sign of this prime is −1. -/
theorem sum15 {F : Domain} {ρ : 𝓞 F.K →+* ℂ} (hd : NumberField.discr F.K = -15)
    (hs : SplitField 32 F) (q : 𝓞 F.K →ₐ[ℤ] ZMod 32)
    (D : Family ℂ F ρ) (T : ∀ i, (D.W i).toAffine.Point) (ht : ∀ i, addOrderOf (T i) = 32)
    (hl : ∀ i, Line (F := F) (D.action i) q (T i))
    (χ : F.Pic →* ℤˣ) (hχ : ∀ I : F.A, Ideal.absNorm I.val = 2 → χ (ClassGroup.mk0 I) = -1) :
    (∑ i, (χ i : ℤ) • image32 (D.W i) (T i)).xCoord = 5/4 := by
  obtain ⟨I,hI,hstep⟩ := two_action hs q D T ht hl
  let i := ClassGroup.mk0 I
  obtain ⟨h,hi⟩ := pic15 F hd I hI
  obtain ⟨hi',he⟩ := two_elements h i hi
  have hχi : χ i = -1 := hχ I hI
  rw [he, Finset.sum_pair hi.symm, map_one, Units.val_one, one_zsmul,
    hχi, Units.val_neg, Units.val_one, neg_smul, one_zsmul, ← sub_eq_add_neg]
  exact two_cycle F hd (D.action 1) _ _ (ht 1) (ht i) (hstep i 1 hi'.symm)
    (hstep 1 i (mul_one i).symm)

#print axioms sum15

end PrimeTwists.Congruent
