import HDirections

/-!
# From a constant difference on lists to the sum over all cyclic neighbors

Choose one generator of each line in the given numbering. The cyclic
projection kills the entire line, so the parameter value agrees with the
corresponding neighbor regardless of this choice.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Descent Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ} [hp : Fact p.Prime]

private theorem line_generator {A : Type} [AddCommGroup A]
    (S : KDSubgroup p (AddSubgroup.torsionBy A (p : ℤ))) :
    ∃ x : AddSubgroup.torsionBy A (p : ℤ),
      addOrderOf x.val = p ∧ AddSubgroup.zmultiples x = S.val := by
  have : Finite S.val := Nat.finite_of_card_ne_zero (S.property.trans_ne hp.out.ne_zero)
  have : Nontrivial S.val := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [S.property]; exact hp.out.one_lt)
  obtain ⟨x, hx⟩ := exists_ne (0 : S.val)
  have hx' : x.val.val ≠ 0 := fun he => hx (Subtype.ext (Subtype.ext he))
  have ht := addOrderOf_eq_prime (AddSubgroup.torsionBy.nsmul_iff.mp x.val.property) hx'
  refine ⟨x.val, ht, ?_⟩
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr x.property)
  rw [Nat.card_zmultiples, S.property]
  have he := addOrderOf_injective (AddSubgroup.torsionBy A (p : ℤ)).subtype
    (AddSubgroup.torsionBy A (p : ℤ)).subtype_injective x.val
  exact (ht.symm.trans he).le

private theorem generators {A : Type} [AddCommGroup A]
    (w : Fin (p+1) ≃ KDSubgroup p (AddSubgroup.torsionBy A (p : ℤ))) :
    ∃ u : Fin (p+1) → A, Directions p u ∧
      ∀ i, ∀ Q ∈ (w i).val, Q.val ∈ AddSubgroup.zmultiples (u i) := by
  choose x hx hs using fun i => line_generator (w i)
  refine ⟨fun i => (x i).val, ⟨hx, ?_⟩, ?_⟩
  · intro i j hij k he
    have he' : x i = k.val • x j := Subtype.ext he
    have : Finite (w j).val :=
      Nat.finite_of_card_ne_zero ((w j).property.trans_ne hp.out.ne_zero)
    apply hij
    apply w.injective
    apply Subtype.ext
    apply AddSubgroup.eq_of_le_of_card_ge
    · rw [← hs i, he']
      exact AddSubgroup.zmultiples_le.mpr ((w j).val.nsmul_mem
        (by rw [← hs j]; exact AddSubgroup.mem_zmultiples _) _)
    · rw [(w i).property, (w j).property]
  · intro i Q hQ
    rw [← hs i] at hQ
    obtain ⟨m, rfl⟩ := hQ
    exact ⟨m, rfl⟩

/-- The same constant difference holds for the sum indexed by any
numbering of the lines in the p-torsion. -/
theorem neighbor_sum (P : Parameter B n) (hc : p.Coprime n) (a : ℤ)
    (R : Tate.Points B.model)
    (h : ∀ (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point),
      addOrderOf T = n → ∀ (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u),
        total P p a W T u hu = R)
    (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    (ht : addOrderOf T = n) (w : ZMod (p+1) ≃ Lines W p) :
    (∑ i, neighbor P W T (w i)) = a • P.overQbar W T + R := by
  let e : Fin (p+1) ≃ ZMod (p+1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  obtain ⟨u, hu, hk⟩ := generators (e.trans w)
  have he := h W T ht u hu
  unfold total at he
  rw [add_comm _ R]
  refine Eq.trans ?_ (sub_eq_iff_eq_add.mp he)
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  symm
  apply neighbor_eq P W T (w (e i)) ht hc (projection W (u i) (hu.1 i)) (projection_degree _ _ _)
  intro Q hQ
  exact (projection_kills_iff _ _ _ _).mpr (hk i Q hQ)

#print axioms neighbor_sum

end PrimeTwists.Hecke
