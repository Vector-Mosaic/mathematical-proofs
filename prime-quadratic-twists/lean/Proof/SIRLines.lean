import KDNumber
import KDIsogGal
import KDInr

/-!
# Inertia on a numbered projective line

A common numbering turns each element of the equation stabilizer into a
translation. To obtain the translation by a prescribed residue, send a
generator of the line numbered zero to a generator of the target line,
up to sign. Thus transitivity on nonzero torsion x-coordinates suffices.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Descent WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {H : Subgroup GQ} {p : ℕ} [hp : Fact p.Prime]

/-- Every displacement is realized on inertia at the torsion prime. -/
def FullRotation (δ : H →* Multiplicative (ZMod (p+1))) : Prop :=
  ∀ a : ZMod (p+1), ∃ u : H, Inr p u ∧ (δ u).toAdd = a

variable {W : WeierstrassCurve Tate.K}

private theorem generator (S : Lines W p) :
    ∃ x : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ),
      x.val ≠ 0 ∧ AddSubgroup.zmultiples x = S.val := by
  have : Finite S.val := Nat.finite_of_card_ne_zero (S.property.trans_ne hp.out.ne_zero)
  have : Nontrivial S.val := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [S.property]; exact hp.out.one_lt)
  obtain ⟨x, hx⟩ := exists_ne (0 : S.val)
  have hx' : x.val.val ≠ 0 := fun he => hx (Subtype.ext (Subtype.ext he))
  refine ⟨x.val, hx', ?_⟩
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr x.property)
  have ht : p • x.val = 0 :=
    Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.val.property)
  rw [Nat.card_zmultiples, S.property, addOrderOf_eq_prime ht (fun he => hx (Subtype.ext he))]

private theorem xCoord_galPoint {g : GQ} (hW : W.map g.toRingHom = W)
    (P : W.toAffine.Point) (hn : P ≠ 0) :
    (galPoint hW P).xCoord = g P.xCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (hn rfl).elim
  rw [galPoint, Point.mapAlong_some, AddEquiv.cast_apply, Point.cast_some hW]
  rfl

/-- Promote transitivity on the Kummer quotient of the nonzero torsion
points to surjectivity on the projective rotation group. -/
theorem numbered_full [W.IsElliptic] {δ : H →* Multiplicative (ZMod (p+1))}
    (hW : ∀ u : H, W.map u.val.toRingHom = W)
    (hin : ∀ g : GQ, Inr p g → g ∈ H)
    (htr : ∀ P Q : W.toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      ∃ g : GQ, Inr p g ∧ g P.xCoord = Q.xCoord)
    (hn : Numbered W δ) : FullRotation δ := by
  obtain ⟨w, hw⟩ := hn
  intro a
  obtain ⟨x, hx, hzero⟩ := generator (w 0)
  obtain ⟨y, hy, ha⟩ := generator (w a)
  obtain ⟨g, hg, hxy⟩ := htr x.val y.val (AddSubgroup.torsionBy.nsmul_iff.mp x.property)
    (AddSubgroup.torsionBy.nsmul_iff.mp y.property) hx hy
  let u : H := ⟨g, hin g hg⟩
  let e := galTorsion (hW u) p
  have hnz : (e x).val ≠ 0 := fun he => hx (congrArg Subtype.val
    (e.injective ((Subtype.ext he).trans (map_zero e).symm)))
  have hcoord : (e x).val.xCoord = y.val.xCoord :=
    (xCoord_galPoint (hW u) x.val hx).trans hxy
  refine ⟨u, hg, w.injective ?_⟩
  have h := hw u (hW u) 0
  rw [add_zero] at h
  rw [← h]
  apply Subtype.ext
  have : Finite (w a).val := Nat.finite_of_card_ne_zero ((w a).property.trans_ne hp.out.ne_zero)
  apply AddSubgroup.eq_of_le_of_card_ge
  · change (w 0).val.map e.toLinearMap.toAddMonoidHom ≤ (w a).val
    rw [← hzero, AddSubgroup.map_le_iff_le_comap, AddSubgroup.zmultiples_le]
    change e x ∈ (w a).val
    have hy' : y ∈ (w a).val := ha ▸ AddSubgroup.mem_zmultiples y
    rcases Point.eq_or_eq_neg_of_xCoord_eq hnz hy hcoord with he | he
    · rwa [show e x = y from Subtype.ext he]
    · rw [show e x = -y from Subtype.ext he]
      exact (w a).val.neg_mem hy'
  · rw [(w a).property, (Wheel.move (galTorsion (hW u) p) (w 0)).property]

#print axioms numbered_full

end PrimeTwists.ShaProof
