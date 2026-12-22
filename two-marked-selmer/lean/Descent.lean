import DescentClass
import DescentPlaces
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Finite

/-!
# Finiteness of the cohomological Selmer group on the two-marked labels

The homomorphism on representative cocycles uses exactly the integral
equation of each label. It maps into the group cut out by the finite
completions of ℚ. The real condition need only hold in the domain.
-/

noncomputable section

open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent

attribute [-instance] DivisionRing.toRatAlgebra in
section
variable {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L] [Algebra ℚ L]
variable (B : Bridge F L (SeparableClosure L))

/-- The embedding of separable closures obtained from the original local
embedding by extension of its codomain. -/
def placeMap : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L :=
  (B.ring.comp sep.toRingEquiv.toRingHom).toRatAlgHom

theorem placeMap_act (g : AbsoluteGaloisGroup L) (a : K) :
    B.ring (toG (absoluteGaloisGroupMap (placeMap B) g) a) = g (B.ring a) := by
  obtain ⟨b,rfl⟩ := sep.surjective a
  have e : ∀ σ, toG σ (sep b) = sep (σ b) :=
    fun σ => absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ σ b
  rw [e]
  exact absoluteGaloisGroupMap_commutes (placeMap B) g b

theorem localEq (x : Label) (L : Type) [Field L] [Algebra ℚ L] :
    (model x).map (Int.castRingHom (SeparableClosure L)) =
      ((curve x)⁄L)⁄(SeparableClosure L) := by
  change (model x).map _ = (((model x).map (algebraMap ℤ ℚ)).map
    (algebraMap ℚ L)).map (algebraMap L (SeparableClosure L))
  rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
  exact congrArg (model x).map (RingHom.ext_int _ _)

def localPoint (x : Label) (L : Type) [Field L] [Algebra ℚ L] :
    Points x (SeparableClosure L) ≃+ ((curve x)⁄L).PointCoeff :=
  (pointCast (localEq x L)).trans ((curve x)⁄L).pointCoeffEquiv

omit [CharZero L] in
theorem localPoint_some (x : Label) {a b : SeparableClosure L}
    (h : ((model x).map (Int.castRingHom (SeparableClosure L))).toAffine.Nonsingular a b) :
    ∃ h', localPoint x L (.some a b h) = ((curve x)⁄L).pointCoeffEquiv (.some a b h') := by
  obtain ⟨h',he⟩ := pointCast_some (localEq x L) h
  exact ⟨h',congrArg ((curve x)⁄L).pointCoeffEquiv he⟩

theorem localPoint_act (x : Label) (g : AbsoluteGaloisGroup L) (P : Points x (SeparableClosure L)) :
    localPoint x L (along x g.toRingEquiv.toRingHom P) = g • localPoint x L P := by
  rcases P with _ | ⟨a,b,h⟩
  · change localPoint x L (along x g.toRingEquiv.toRingHom 0) = g • localPoint x L 0
    rw [map_zero,map_zero,smul_zero]
  obtain ⟨_,h₁⟩ := localPoint_some (L := L) x h
  obtain ⟨h',ha⟩ := along_some x g.toRingEquiv.toRingHom h
  obtain ⟨_,h₂⟩ := localPoint_some (L := L) x h'
  rw [h₁,smul_pointCoeffEquiv,Point.map_some,ha,h₂]
  rfl

theorem localPoint_image (x : Label) (P : Points x K) :
    localPoint x L (along x B.ring P) =
      (curve x).pointCoeffBaseChange (placeMap B) (globalPoint x P) := by
  rcases P with _ | ⟨a,b,h⟩
  · change localPoint x L (along x B.ring 0) =
      (curve x).pointCoeffBaseChange (placeMap B) (globalPoint x 0)
    rw [map_zero,map_zero,map_zero,map_zero]
  obtain ⟨_,h₁⟩ := globalPoint_some (x := x) h
  obtain ⟨h',ha⟩ := along_some x B.ring h
  obtain ⟨_,h₂⟩ := localPoint_some (L := L) x h'
  rw [h₁,pointCoeffBaseChange_pointCoeffEquiv_some,ha,h₂]
  have hl (t : K) : placeMap B (sep.symm t) = B.ring t :=
    congrArg B.ring (sep.apply_symm_apply t)
  simp only [hl]

/-- A local coboundary in E remains a coboundary after coefficient
inclusion and pullback of the Galois action. -/
theorem vanishes {x : Label} (z : everywhere x) (hz : z.val ∈ trivialAt F x) :
    (curve x).pointRes (placeMap B)
      (explicitCoeff1 _ _ ((curve x).torsionCoeffIncl 2) continuous_of_discreteTopology
        (asClass x z)) = 0 := by
  rw [asClass,AddMonoidHom.comp_apply,H1pi,QuotientAddGroup.mk'_apply,explicitCoeff1_mk,
    pointRes_eq_explicitMap1,explicitMap1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  obtain ⟨Q,hQ⟩ := B.trivial hz
  refine ⟨localPoint x L Q,fun g => ?_⟩
  change g • localPoint x L Q - localPoint x L Q =
    (curve x).pointCoeffBaseChange (placeMap B)
      (globalPoint x (z.val (toG (absoluteGaloisGroupMap (placeMap B) g))))
  rw [← localPoint_image,hQ g _ (placeMap_act B g),map_sub,localPoint_act]

def atPlace (v : Place) : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) :=
  placeMap (padicBridge v)

theorem image_mem {x : Label} (z : everywhere x) :
    asClass x z ∈ (curve x).selmerGroup atPlace 2 := by
  rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
  intro v
  exact vanishes (padicBridge v) z
    (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_inf.mp z.property).2
      (Rat.HeightOneSpectrum.primesEquiv v))

def compare (x : Label) : everywhere x →+ (curve x).selmerGroup atPlace 2 :=
  (asClass x).codRestrict _ image_mem

theorem compare_ker (x : Label) : (compare x).ker = (coboundary x).range := by
  rw [compare,AddMonoidHom.ker_codRestrict,asClass_ker]

end
end TwoMarked.Selmer.Descent

namespace TwoMarked.Selmer
open Descent

attribute [-instance] DivisionRing.toRatAlgebra in
/-- Every smooth label has finite cohomological 2-Selmer group. The
target has only the finite-place conditions, which suffice for finiteness. -/
theorem finite {x : Label} (hΔ : (model x).Δ ≠ 0) : Finite (Sel₂ x) := by
  let : (curve x).IsElliptic := elliptic hΔ
  let : Finite ((curve x).selmerGroup atPlace 2) := (curve x).finite_selmerGroup 2 atPlace
  unfold Sel₂
  rw [← compare_ker]
  exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective (Descent.compare x))

/-- The F₂-vector space structure comes from the explicit calculation
on quotient classes in Selmer.lean. -/
abbrev vectorSpace (x : Label) : Module (ZMod 2) (Sel₂ x) :=
  AddCommGroup.zmodModule (fun z => (two_nsmul z).trans (killed_by_two x z))

/-- The dimension of the 2-Selmer group, without subtracting rational
torsion or making an assertion about the Mordell–Weil rank. -/
def dimension (x : Label) : ℕ :=
  letI := vectorSpace x
  Module.finrank (ZMod 2) (Sel₂ x)

theorem order_eq_two_pow {x : Label} (hΔ : (model x).Δ ≠ 0) :
    order x = 2 ^ dimension x := by
  let := vectorSpace x
  let : Finite (Sel₂ x) := finite hΔ
  change Nat.card (Sel₂ x) = 2 ^ Module.finrank (ZMod 2) (Sel₂ x)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]

theorem order_pos {x : Label} (hΔ : (model x).Δ ≠ 0) : 0 < order x := by
  rw [order_eq_two_pow hΔ]
  exact pow_pos (by decide) _

end TwoMarked.Selmer

#print axioms TwoMarked.Selmer.Descent.image_mem
#print axioms TwoMarked.Selmer.finite
#print axioms TwoMarked.Selmer.order_eq_two_pow
#print axioms TwoMarked.Selmer.order_pos
