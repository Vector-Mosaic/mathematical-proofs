import Selmer

/-!
# Local coboundaries over comparable closures

An inclusion of characteristic-zero fields F → L sends the witness over
the algebraic closure of F to a witness over the separable closure of L.
No two-torsion constraint is imposed on the local witness.
-/

noncomputable section
open scoped Classical
open WeierstrassCurve.Affine IsDedekindDomain NumberField

namespace TwoMarked.Selmer.Descent

variable (F L S : Type) [Field F] [Field L] [Field S] [CharZero F] [CharZero S] [Algebra L S]

structure Bridge where
  lift : AlgebraicClosure F →ₐ[ℚ] S
  compat : ∀ g : S ≃ₐ[L] S,
    ∃ δ : LocalGroup F, ∀ t, lift (δ t) = g (lift t)

def extend [Algebra F L] [IsAlgClosed S] : Bridge F L S := by
  letI : Algebra F S :=
    ((algebraMap L S).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L S := IsScalarTower.of_algebraMap_eq' rfl
  let i : AlgebraicClosure F →ₐ[F] S := IsAlgClosed.lift
  refine ⟨i.toRingHom.toRatAlgHom, fun g => ?_⟩
  let : Algebra (AlgebraicClosure F) S := i.toRingHom.toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) S :=
    IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  exact ⟨(g.restrictScalars F).restrictNormal (AlgebraicClosure F), fun t =>
    AlgEquiv.restrictNormal_commutes (g.restrictScalars F) _ t⟩

variable {F L S}

def Bridge.image (B : Bridge F L S) : K →ₐ[ℚ] S :=
  B.lift.comp (embedding F)

def Bridge.ring (B : Bridge F L S) : K →+* S := B.image.toRingHom

/-- Using an explicit ring map keeps the comparison independent of which
rational scalar tower is used by the arithmetic coefficient model. -/
def along [DecidableEq F] [DecidableEq S] (x : Label) (f : F →+* S) : Points x F →+ Points x S :=
  Point.map (W' := (model x).toAffine) f.toRatAlgHom

theorem along_some [DecidableEq F] [DecidableEq S] (x : Label) (f : F →+* S) {a b : F}
    (h : ((model x).toAffine.baseChange F).Nonsingular a b) :
    ∃ h', along x f (.some a b h) = .some (f a) (f b) h' :=
  ⟨_,Point.map_some f.toRatAlgHom h⟩

theorem Bridge.trivial [DecidableEq S] (B : Bridge F L S) {x : Label} {z : Cochain x}
    (hz : z ∈ trivialAt F x) :
    ∃ P : Points x S,
      ∀ (g : S ≃ₐ[L] S) (σ : G),
        (∀ a, B.ring (σ a) = g (B.ring a)) →
        along x B.ring (z σ) = along x g.toRingEquiv.toRingHom P - P := by
  unfold along Bridge.ring
  obtain ⟨Q,hQ⟩ := hz
  refine ⟨Point.map (W' := (model x).toAffine) B.lift Q, fun g σ hs => ?_⟩
  obtain ⟨δ,hδ⟩ := B.compat g
  have e : σ = restrict F δ := by
    apply AlgEquiv.ext
    intro a
    apply B.image.injective
    rw [hs]
    change g (B.lift (embedding F a)) = B.lift (embedding F (restrict F δ a))
    rw [restrict_apply,hδ]
  have H : B.lift.comp (δ.restrictScalars ℚ).toAlgHom =
      g.toRingEquiv.toRingHom.toRatAlgHom.comp B.lift := AlgHom.ext hδ
  erw [e,Point.map_map]
  have he := congrArg (Point.map (W' := (model x).toAffine) B.lift) (hQ δ)
  unfold push localAct at he
  erw [map_sub,Point.map_map,Point.map_map,H] at he
  exact he

abbrev Place := HeightOneSpectrum (𝓞 ℚ)

scoped instance padicPrime (v : Place) : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩

scoped instance completionCharZero (v : Place) : CharZero (v.adicCompletion ℚ) :=
  charZero_of_injective_algebraMap (algebraMap ℚ _).injective

attribute [-instance] DivisionRing.toRatAlgebra in
def padicBridge (v : Place) :
    Bridge (Padic (Rat.HeightOneSpectrum.primesEquiv v).val) (v.adicCompletion ℚ)
      (SeparableClosure (v.adicCompletion ℚ)) := by
  letI : Algebra ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v).val) := DivisionRing.toRatAlgebra
  letI : Algebra (Padic (Rat.HeightOneSpectrum.primesEquiv v).val) (v.adicCompletion ℚ) :=
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingHom.toAlgebra
  exact extend _ _ _

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.Bridge.trivial
#print axioms TwoMarked.Selmer.Descent.padicBridge
