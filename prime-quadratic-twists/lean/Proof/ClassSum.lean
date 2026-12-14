import ClassSheet
import FieldPoint
import OneSeed

/-!
# A common sum of the individual algebraic CM images

The group is the ideal class group, with its multiplication. A field
of definition for the finite sum is constructed from its coordinates.
The Artin law below is a hypothesis on the unweighted images only.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors WeierstrassCurve
open TauCeti
variable {B : ShortCurve} {D d : ℤ}

/-- Main theorem of complex multiplication at split rational primes.
Changing the extension of Frobenius permits either ideal above p. -/
def ArtinAt (B : ShortCurve) (X : Images) : Prop :=
  ∀ D d (S : Sheet B D d), ∃ T : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ T →
    kroneckerSym (NumberField.discr S.F.K) p = 1 → ∀ g : GQ,
    ∃ P : S.F.A, Ideal.absNorm P.val = p ∧
    ∀ i, Tate.act B.model (g * frob p * g⁻¹) (S.points X i) =
      S.points X (ClassGroup.mk0 P * i)

abbrev Artin (X : Images) : Prop := ∀ B, ArtinAt B X

namespace Sheet
variable (S : Sheet B D d) (R R' : Reps B S.F) (X : Images)

def total : Tate.Points B.model :=
  ∑ i, kroneckerSym D (R.deg i) • S.points X i

theorem invariant : S.total R X = S.total R' X := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (S.reps R').same (R.I i) i (R.cls i) ((S.reps R).wt_unit i).ne_zero
  rw [← (S.reps R).weight_rep i, ← (S.reps R').weight_rep i]
  exact congrArg (fun z : ℤ => z • S.points X i) h

theorem total_swap (hb : 2 < d.natAbs) :
    (S.reverse hb).total R X = S.total R X := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change kroneckerSym d (R.deg i) • S.points X i = _
  rw [← (S.reps R).swap.character_apply i, ← (S.reps R).character_apply i,
    (S.reps R).character_swap i]

theorem split (a : ArtinAt B X) : (S.reps R).SplitAction B (S.points X) := by
  obtain ⟨T, ht⟩ := a D d S
  refine ⟨T, fun p hp hp' hχ g => ?_⟩
  obtain ⟨P,hn,hg⟩ := ht p hp hp' (by rwa [S.disc]) g
  exact ⟨ClassGroup.mk0 P, P, hn, rfl, hg⟩
end Sheet

/-- A number-field presentation of the actual algebraic point. -/
structure AtPoint (B : ShortCurve) (D d : ℤ) (P : Tate.Points B.model) where
  Y : GenusPoint B
  ι : Y.field →ₐ[ℚ] Tate.K
  h : P = Tate.embedPoint B ι Y.point
  qD : QuadraticAction D
  qd : QuadraticAction d

abbrev Realization (X : Images) (S : Sheet B D d) (R : Reps B S.F) :=
  AtPoint B D d (S.total R X)

theorem realize (X : Images) (S : Sheet B D d) (R : Reps B S.F) :
    Nonempty (Realization X S R) := by
  obtain ⟨Y, ι, h⟩ := field_point B (S.total R X)
  obtain ⟨qD⟩ := QuadraticAction.exists S.h.fixed.ne_zero
  obtain ⟨qd⟩ := QuadraticAction.exists S.h.varying.ne_zero
  exact ⟨Y, ι, h.symm, qD, qd⟩

variable {X : Images} {S : Sheet B D d} {R : Reps B S.F}
namespace Realization
variable (Z : Realization X S R)

def toClass (a : ArtinAt B X) : ClassPoint B D d where
  height := Z.Y
  ι := Z.ι
  qD := Z.qD
  qd := Z.qd
  J := S.F.Pic
  degree := R.deg
  f := S.points X
  reps := S.reps R
  hsum := Z.h
  split := S.split R X a

def reverse (hb : 2 < d.natAbs) : Realization X (S.reverse hb) R :=
  ⟨Z.Y, Z.ι, (S.total_swap R X hb).trans Z.h, Z.qd, Z.qD⟩

theorem mirrored (a : ArtinAt B X) (hb : 2 < d.natAbs) :
    (Z.reverse hb).toClass a = Varying.mirror (Z.toClass a) := rfl

end Realization

/-- This collection is a definition. Its inhabitants are constructed from
single class images by the preceding lemmas. -/
def collection (X : Images) : CMCollection :=
  fun B D d Y => ∃ (S : Sheet B D d) (R : Reps B S.F) (Z : Realization X S R)
    (a : ArtinAt B X), Y = Z.toClass a

theorem reversible (X : Images) : Varying.Reversible (collection X) := by
  rintro B D d _ hb Y ⟨S, R, Z, a, rfl⟩
  exact ⟨S.reverse hb, R, Z.reverse hb, a, (Z.mirrored a hb).symm⟩

theorem seed (a : ArtinAt B X) (h : HeegnerPair (conductor B) D d) :
    ∃ Y : ClassPoint B D d, collection X B D d Y := by
  obtain ⟨S⟩ := exists_sheet h
  obtain ⟨R, _⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  exact ⟨Z.toClass a, S, R, Z, a, rfl⟩

#print axioms Sheet.invariant
#print axioms Realization.mirrored
#print axioms reversible
#print axioms seed
end PrimeTwists.Canonical
