import ClassPacket
import OrientedLift
import TorsionAction

/-!
# From an oriented CM correspondence to all the reduction witnesses

The geometric input involves one tangent and the individual images.
For a given field its bijection covers the entire packet, before
making any choices of ideals. Integral ideals enter only when using
the maps on torsion. In particular the initial representatives can
be fixed first and the reduction prime chosen later.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical WeierstrassCurve NumberField nonZeroDivisors OrderTate
open CMWindow

variable {B : ShortCurve} {p : ℕ} [hp : Fact p.Prime] {s : Fibre B p}
    {D d : ℤ} {m : ℕ} {M : ReductionModel (conductor B) D s}
    {F : Domain} {H : Fundamental D m} {X : Images}

/-- Classical geometric hypotheses at a fixed place and fundamental
discriminant. The map sends an oriented embedding class to its pair of
level quotient and ideal class. The map on torsion is for the ideal
isogeny towards the principal class, in the chosen symplectic bases. -/
structure AtModel {n : ℕ} (M : ReductionModel n D s) (H : Fundamental D m)
    (F : Domain) (images : Packet n F → Tate.Points B.model) where
  t : s.field
  root : t ^ 2 = algebraMap (ZMod p) s.field ((1 - 4 * c D m : ℤ) : ZMod p)
  distinct : t ≠ -t
  param : AtRoot H M t ≃ Packet n F
  action : ∀ o, level (param o) = (M.read H o.val).2
  specialize : ∀ o, (M.point o.val.1).val = s.red (images (param o))
  transport : ∀ (I : F.A), (Ideal.absNorm I.val).Coprime
      ((NumberField.discr F.K).natAbs * (2 * n)) →
    (Ideal.absNorm I.val).Coprime p →
    ∀ o o', (param o).1 = (param o').1 → (param o).2 = ClassGroup.mk0 I →
      (param o').2 = 1 → ∀ j,
        TorsionMap H o.val o'.val j (Ideal.absNorm I.val)

abbrev Correspondence (X : Images) (M : ReductionModel (conductor B) D s)
    (H : Fundamental D m) (F : Domain) :=
  AtModel M H F (fun u => X B F u.1 u.2)

/-- Away from finitely many places one system of supersingular orders
works for all fundamental indices. The parameterization is allowed
to vary with the quadratic field. It has no genus-sum argument. -/
def LiftAt (B : ShortCurve) (X : Images) : Prop :=
  ∀ (D : ℤ), (∃ d, HeegnerPair (conductor B) D d) →
    ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime (conductor B) → 3 < p →
      ∃ M : ReductionModel (conductor B) D s, ∀ (m : ℕ) (e : ℤ), e.natAbs = m →
        HeegnerPair (conductor B) D e → legendreSym p (disc D m) = -1 →
        ∀ (H : Fundamental D m) (F : Domain), NumberField.discr F.K = D*e →
          Nonempty (Correspondence X M H F)

abbrev LiftLaw (X : Images) : Prop := ∀ B, LiftAt B X

namespace Correspondence

def unordered (L : Correspondence X M H F) : Unordered M m :=
  forget H L.t L.root L.distinct L.param level L.action

variable {S : Sheet B D d} {R : Reps B S.F}
    (L : Correspondence X M H S.F)

theorem specializes (i : S.F.Pic) (o : M.Orbits m)
    (h : L.unordered.q H o = (S.quotient, i)) :
    (M.point o.1).val = s.red (S.points X i) := by
  obtain ⟨v, hv, hv'⟩ := forget_q_index H L.t L.root L.distinct L.param level L.action o
  have he : L.param v = (S.quotient, i) := hv'.symm.trans h
  have hh := L.specialize v
  rw [hv, he] at hh
  exact hh

def atLevel (a : ArtinAt B X) (Z : Realization X S R) (hg : ∀ i, (R.norm i).Coprime p) :
    L.unordered.AtLevel H S.l (Z.toClass a) where
  base := (1 : S.F.Pic)
  classes := S.classEquiv
  specialize := L.specializes
  isogeny := by
    intro i o o' ho ho' ht ht' j
    let u : AtRoot H M L.t := ⟨o,ht⟩
    let v : AtRoot H M L.t := ⟨o',ht'⟩
    have hu : L.param u = (S.quotient, i) :=
      (forget_q H L.t L.root L.distinct L.param level L.action u).symm.trans ho
    have hv : L.param v = (S.quotient, 1) :=
      (forget_q H L.t L.root L.distinct L.param level L.action v).symm.trans ho'
    exact (L.transport (R.I i) (R.good i) (hg i) u v (by rw [hu,hv])
      (by rw [hu]; exact (R.cls i).symm) (by rw [hv]) j).matrix ((S.reps R).good i)

theorem allLevels (L : Correspondence X M H F) (a : ArtinAt B X)
    (h : HeegnerPair (conductor B) D d) (he : d.natAbs = m)
    (hd : NumberField.discr F.K = D*d)
    (l : Level.Values (conductor B)) (hl : Level.Satisfies (conductor B) (c D m) l) :
    ∃ Y : ClassPoint B D d, collection X B D d Y ∧ Nonempty (L.unordered.AtLevel H l Y) := by
  let S : Sheet B D d := ⟨h,F,hd,l,by rwa [Domain.c, hd, ← pair_disc h he]⟩
  obtain ⟨R,hg⟩ := choose_reps B F p hp.out.ne_zero
  obtain ⟨Z⟩ := realize X S R
  exact ⟨Z.toClass a, ⟨S,R,Z,a,rfl⟩, ⟨L.atLevel a Z hg⟩⟩
end Correspondence

theorem local_reduction (g : LiftAt B X) : Varying.LocalLifts B (collection X) := by
  rintro D d h Y ⟨S, R, Z, a, rfl⟩
  obtain ⟨b, hb, hg⟩ := g D ⟨d,h⟩
  refine ⟨b * R.exclude, mul_ne_zero hb R.exclude_ne, ?_⟩
  intro p hp s hc hn h3
  obtain ⟨hc, hr⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨M,hM⟩ := hg p s hc hn h3
  refine ⟨M, ?_⟩
  intro m e he hh hi H
  by_cases h₀ : e = d
  · subst e
    obtain ⟨L⟩ := hM m d he hh hi H S.F S.disc
    exact ⟨L.unordered, L.allLevels a h he S.disc,
      fun _ => ⟨S.l, ⟨L.atLevel a Z (R.avoids p hr)⟩⟩⟩
  · obtain ⟨F,hF⟩ := pair_field hh
    obtain ⟨L⟩ := hM m e he hh hi H F hF
    exact ⟨L.unordered, L.allLevels a hh he hF, fun h' => (h₀ h').elim⟩

theorem reduction (a : Artin X) (g : LiftLaw X) :
    ReductionInput conductor (collection X) where
  seed B _ _ := seed (a B)
  lift B := local_reduction (g B)

#print axioms Correspondence.specializes
#print axioms Correspondence.atLevel
#print axioms Correspondence.allLevels
#print axioms reduction
end PrimeTwists.Canonical
