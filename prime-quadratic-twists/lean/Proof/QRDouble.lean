import KDNumber
import KDNeighbor
import KDLinear
import KDLinearTransport

/-!
# Parametrization values on two successive cyclic quotients

At distinct primes the first projection transports the entire torsion
space at the second prime bijectively. A map of degree p q killing the
two lines factors through the first projection, and its remaining factor
realizes the second neighbor. Thus the marked value is symmetric in the
two lines.
-/

noncomputable section
namespace PrimeTwists.Descent
open TauCeti Isogeny WeierstrassCurve.Affine Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n : ℕ} (P : Parameter B n)
  (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
  {p : ℕ} [hp : Fact p.Prime] (U : Lines W p)

/-- The geometric kernel used in the definition of a neighbor. -/
private def lineKernel : AddSubgroup (W⁄Tate.K).toAffine.Point :=
  U.val.map ((Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom.comp
    (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)).subtype)

omit [W.IsElliptic] hp in
private theorem lineKernel_card : Nat.card (lineKernel W U) = p := by
  unfold lineKernel
  refine (AddSubgroup.card_map_of_injective ?_).trans U.property
  intro x y h
  exact Subtype.ext ((Point.equivBaseChangeSelf W.toAffine).injective h)

private instance : Finite (lineKernel W U) :=
  Nat.finite_of_card_ne_zero ((lineKernel_card W U).trans_ne hp.out.ne_zero)

/-- The quotient equation underlying a single neighbor. -/
abbrev lineQuotient := veluCurve W.toAffine (lineKernel W U)

/-- The projection underlying a single neighbor. -/
def lineProjection : Isogeny W.toAffine (lineQuotient W U).toAffine :=
  veluIsogeny W.toAffine (lineKernel W U)

theorem lineProjection_degree : (lineProjection W U).degree = p :=
  (degree_veluIsogeny _ _).trans (lineKernel_card W U)

theorem lineProjection_kills (X : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ))
    (hX : X ∈ U.val) : (lineProjection W U).toPointHom X.val = 0 := by
  rw [← mem_ker_iff_toPointHom_eq_zero, lineProjection, ker_veluIsogeny]
  exact ⟨X, hX, rfl⟩

theorem lineProjection_order (ht : addOrderOf T = n) (hc : p.Coprime n) :
    addOrderOf ((lineProjection W U).toPointHom T) = n := by
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
  exact preserved_order _ (by rw [lineProjection_degree]; exact hc) _ ht

theorem neighbor_lineProjection :
    neighbor P W T U =
      P.overQbar (lineQuotient W U) ((lineProjection W U).toPointHom T) := rfl

variable {q : ℕ} [hq : Fact q.Prime] (V : Lines W q) (hpq : p ≠ q)

private theorem lineProjection_coprime (hpq : p ≠ q) :
    (lineProjection W U).degree.Coprime q := by
  rw [lineProjection_degree]
  exact (Nat.coprime_primes hp.out hq.out).mpr hpq

/-- Projection along U carries the q-torsion lines bijectively. -/
def lineTransport (hpq : p ≠ q) : Lines W q ≃ Lines (lineQuotient W U) q :=
  Wheel.transport (isogenyLinear (lineProjection W U) (lineProjection_coprime W U hpq))

/-- First quotient by U and then by the image of V. -/
def doubleNeighbor (hpq : p ≠ q) : Tate.Points B.model :=
  neighbor P (lineQuotient W U) ((lineProjection W U).toPointHom T) (lineTransport W U hpq V)

private theorem composite_value {A C D : WeierstrassCurve Tate.K}
    [A.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (g : Isogeny C.toAffine D.toAffine) (f : Isogeny A.toAffine C.toAffine)
    (X : A.toAffine.Point) :
    (g.comp f).toPointHom X = g.toPointHom (f.toPointHom X) := by
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom,
    Hom.pointMap_ofIsogeny_eq_toPointHom]

/-- The two projections compose to a map of degree p q killing both
original lines, with no assumptions on the marking. -/
theorem doubleNeighbor_exists :
    ∃ (A : WeierstrassCurve Tate.K) (_ : A.IsElliptic)
      (φ : Isogeny W.toAffine A.toAffine), φ.degree = p * q ∧
      (∀ X ∈ U.val, φ.toPointHom X.val = 0) ∧
      (∀ Y ∈ V.val, φ.toPointHom Y.val = 0) ∧
      doubleNeighbor P W T U V hpq = P.overQbar A (φ.toPointHom T) := by
  let V' := lineTransport W U hpq V
  let ψ := lineProjection (lineQuotient W U) V'
  refine ⟨lineQuotient (lineQuotient W U) V', inferInstance, ψ.comp (lineProjection W U),
    ?_, ?_, ?_, ?_⟩
  · rw [degree_comp, lineProjection_degree, lineProjection_degree W U, Nat.mul_comm]
  · intro X hX
    rw [composite_value, lineProjection_kills W U X hX, map_zero]
  · intro Y hY
    let f := isogenyLinear (lineProjection W U) (lineProjection_coprime W U hpq)
    have hm : f Y ∈ V'.val := (Wheel.mem_transport f V Y).mpr hY
    rw [composite_value, ← isogenyLinear_apply _ (lineProjection_coprime W U hpq) Y]
    exact lineProjection_kills (lineQuotient W U) V' (f Y) hm
  · rw [composite_value]
    exact neighbor_lineProjection P _ _ V'

/-- A map killing both lines factors through the first projection.
The remaining degree-q factor kills the transported line, so it computes
the second neighbor by the single-quotient comparison. -/
theorem doubleNeighbor_eq (ht : addOrderOf T = n) (hc : p.Coprime n) (hd : q.Coprime n)
    {A : WeierstrassCurve Tate.K} [A.IsElliptic] (φ : Isogeny W.toAffine A.toAffine)
    (hφ : φ.degree = p * q)
    (hk : ∀ X ∈ U.val, φ.toPointHom X.val = 0)
    (hl : ∀ Y ∈ V.val, φ.toPointHom Y.val = 0) :
    doubleNeighbor P W T U V hpq = P.overQbar A (φ.toPointHom T) := by
  have hle : lineKernel W U ≤ φ.ker := by
    rintro _ ⟨X, hX, rfl⟩
    exact (φ.mem_ker_iff_toPointHom_eq_zero _).mpr (hk X hX)
  obtain ⟨e, he, -⟩ := (existsUnique_comp_veluIsogeny_eq_iff_le_ker W.toAffine
    (lineKernel W U) φ).mpr hle
  let f : Isogeny (lineQuotient W U).toAffine A.toAffine := e
  have hf : f.comp (lineProjection W U) = φ := he
  have hdeg : f.degree = q := by
    have hh := congrArg Isogeny.degree hf
    rw [degree_comp, lineProjection_degree, hφ, Nat.mul_comm p q] at hh
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hh
  rw [← hf, composite_value, doubleNeighbor]
  apply neighbor_eq P _ _ _ (lineProjection_order W T U ht hc) hd f hdeg
  rintro _ ⟨Y, hY, rfl⟩
  change f.toPointHom ((isogenyLinear (lineProjection W U)
    (lineProjection_coprime W U hpq) Y).val) = 0
  rw [isogenyLinear_apply, ← composite_value, hf, hl Y hY]

/-- Quotienting in either order gives the same parameter value. -/
theorem doubleNeighbor_swap (ht : addOrderOf T = n) (hc : p.Coprime n) (hd : q.Coprime n) :
    doubleNeighbor P W T U V hpq = doubleNeighbor P W T V U hpq.symm := by
  obtain ⟨A, hA, φ, hφ, hk, hl, he⟩ := doubleNeighbor_exists P W T U V hpq
  exact he.trans (doubleNeighbor_eq P W T V U hpq.symm ht hd hc φ
    (hφ.trans (Nat.mul_comm p q)) hl hk).symm

#print axioms lineProjection_degree
#print axioms lineProjection_kills
#print axioms lineProjection_order
#print axioms neighbor_lineProjection
#print axioms lineTransport
#print axioms doubleNeighbor
#print axioms doubleNeighbor_exists
#print axioms doubleNeighbor_eq
#print axioms doubleNeighbor_swap

end PrimeTwists.Descent
