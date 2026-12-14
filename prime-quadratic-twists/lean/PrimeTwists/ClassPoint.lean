module

public import PrimeTwists.CMReciprocity
public import PrimeTwists.GenusCharacter
public import PrimeTwists.Division
public import PrimeTwists.Height

@[expose] public section

/-!
# CM reciprocity and two reductions of an actual algebraic point

The input at one index is the individual class images, ideal representatives,
translation at split primes, and a field of definition. All actions
take place in the algebraic closure used for the division fields.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve
open TauCeti Orientations

/-- The class images on the fixed curve, weighted by the genus
character. The last field is the action at split primes. -/
structure ClassPoint (B : ShortCurve) (D d : ℤ) where
  height : GenusPoint B
  ι : height.field →ₐ[ℚ] Tate.K
  qD : QuadraticAction D
  qd : QuadraticAction d
  J : Type
  [group : CommGroup J]
  [fin : Fintype J]
  degree : J → ℤ
  f : J → Tate.Points B.model
  reps : CM.Representatives D d J degree
  hsum : ∑ i, kroneckerSym D (degree i) • f i = Tate.embedPoint B ι height.point
  split : reps.SplitAction B f

attribute [instance] ClassPoint.group ClassPoint.fin
variable {B : ShortCurve} {D d : ℤ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

namespace ClassPoint
variable (Y : ClassPoint B D d)

def κ : Y.J →* ℤˣ := Y.reps.character

theorem hκ (i : Y.J) : (Y.κ i : ℤ) = kroneckerSym D (Y.degree i) :=
  Y.reps.character_apply i

theorem hrec : ∀ g : GQ, Y.qD.χ g = Y.qd.χ g →
    ∃ c : Y.J, Y.κ c = Y.qD.χ g ∧ ∀ i, Tate.act B.model g (Y.f i) = Y.f (c * i) :=
  Y.reps.reciprocity Y.qD Y.qd B Y.f Y.split

def point : Tate.Points B.model := Tate.embedPoint B Y.ι Y.height.point

theorem criterion {v : ℂ} (h : Y.height.HeightIdentity v) : addOrderOf Y.point = 0 ↔ v ≠ 0 := by
  rw [point, Tate.embedPoint_order]
  exact Y.height.criterion h

theorem eigen : ∀ g : GQ, Y.qD.χ g = Y.qd.χ g →
    Tate.act B.model g Y.point = (Y.qd.χ g : ℤ) • Y.point :=
  Tate.genus_eigen B Y.qD Y.qd Y.ι Y.height.point Y.degree Y.f Y.κ Y.hsum Y.hκ Y.hrec

theorem source (s : Fibre B p) : Y.point ∈ s.source :=
  s.mem_source (Tate.genus_fixed_sq B Y.qD Y.qd Y.point Y.eigen (frob p))

theorem detecting (hd : D * d < 0) (hv : addOrderOf Y.point = 0) (u : ℕ) :
    ChebotarevClass (Detects B Y.point (Y.qD.χ * Y.qd.χ) u) :=
  genus_detection Y.qD Y.qd Y.point hd Y.eigen hv u

end ClassPoint

variable {U : Type} [CommGroup U] {k : ℕ} {s : Fibre B p}
    {W : ShellData.TorsionShell s.small U k} {β : Labels k}

/-- At one orientation, the CM correspondence with its transports
on torsion and specialization of the class images. -/
structure OrientedCM (s : Fibre B p) (W : ShellData.TorsionShell s.small U k) (β : Labels k)
    (Y : ClassPoint B D d) where
  C : W.data.CMChoice β Y.J
  i₀ : Y.J
  transport : ∀ i j, Transport (W.plane C i j) (W.plane C i₀ j) (Y.degree i)
  hred : ∀ i, (W.P (C.index i).val.1).val = s.red (Y.f i)

namespace OrientedCM
variable {Y : ClassPoint B D d} (X : OrientedCM s W β Y)

def images (i : Y.J) : s.source :=
  ⟨Y.f i, show s.red (Y.f i) ∈ s.small from X.hred i ▸ (W.P (X.C.index i).val.1).property⟩

theorem red_images (i : Y.J) : W.P (X.C.index i).val.1 = s.onSource (X.images i) :=
  Subtype.ext (X.hred i)

variable (hD : D ≡ 1 [ZMOD 4]) (hs : Squarefree D.natAbs)
  (index : W.J ≃ ↥D.natAbs.primeFactors) (hr : ∀ j, W.r j = (index j).val)
  (t : Fibre B q)

include hD hs index hr in
theorem descend :
    AddSubgroup.inclusion (inf_le_left : s.source ⊓ t.source ≤ s.source)
      ⟨Y.point,Y.source s,Y.source t⟩ = W.genusPoint Y.degree X.images := by
  apply s.source.subtype_injective
  rw [W.genusPoint_eq_kronecker hD hs index hr, map_sum]
  simp_rw [map_zsmul]
  exact Y.hsum.symm

def reductions : Reductions s.small t.small :=
  W.reductions X.C X.i₀ Y.degree X.transport X.images s.onSource X.red_images
    (AddSubgroup.inclusion (inf_le_left : s.source ⊓ t.source ≤ s.source))
    ⟨Y.point,Y.source s,Y.source t⟩ (X.descend hD hs index hr t)
    (t.onSource.comp (AddSubgroup.inclusion inf_le_right)) (by
      intro a n ha hz
      apply Subtype.ext
      apply t.faithful a n
      · exact congrArg Subtype.val ha
      · exact congrArg Subtype.val hz)

theorem order :
    let z := X.reductions hD hs index hr t
    addOrderOf (z.reduce z.point) = addOrderOf (s.red Y.point) :=
  s.onSource_order ⟨Y.point,Y.source s⟩

theorem infinite : (X.reductions hD hs index hr t).infinite ↔ addOrderOf Y.point = 0 := by
  let H := s.source ⊓ t.source
  exact (congrArg (· = 0)
    (addOrderOf_injective H.subtype H.subtype_injective
      (⟨Y.point,Y.source s,Y.source t⟩ : H)).symm).to_iff

end OrientedCM

#print axioms ClassPoint.detecting
#print axioms OrientedCM.order
#print axioms OrientedCM.infinite
end PrimeTwists
