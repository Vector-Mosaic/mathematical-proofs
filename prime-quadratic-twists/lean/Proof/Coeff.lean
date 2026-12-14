import PrimeTwists.Deligne
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.RingTheory.AdicCompletion.IntegralClosure
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure

noncomputable section
namespace PrimeTwists.Aux
open scoped Classical
open TauCeti HeckeRing.GL2 ComplexAdic ModularFormClass

open IntermediateField
variable (ι : ℂ →+* B)
theorem field_lift (F : IntermediateField ℚ ℂ) [NumberField F] :
    ∃ K : IntermediateField ℚ_[2] B, FiniteDimensional ℚ_[2] K ∧
      ∀ z ∈ F, ι z ∈ K := by
  let i : F →ₐ[ℚ] B := ι.toRatAlgHom.comp F.val
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ F
  let K := IntermediateField.adjoin ℚ_[2] ({i x} : Set B)
  have hx' : IsIntegral ℚ (i x) := (Algebra.IsIntegral.isIntegral x).map i
  let := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := ℚ_[2]) (A := B)
    (by intro y; exact (map_ratCast (algebraMap ℚ_[2] B) y).symm)
  refine ⟨K, IntermediateField.adjoin.finiteDimensional hx'.tower_top, fun z hz => ?_⟩
  have hin : IntermediateField.adjoin ℚ ({x} : Set F) ≤
      (K.restrictScalars ℚ).comap i := by
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin ℚ_[2] _ (Set.mem_singleton _))
  exact hin (show (⟨z,hz⟩ : F) ∈ IntermediateField.adjoin ℚ ({x} : Set F) by rw [hx]; exact mem_top)

/-- A bounded embedding into ℂ₂ extends to a finite integral algebra that
is a domain. Integrality of the larger ring keeps all images bounded. -/
theorem lift_map {A T : Type} [CommRing A] [IsDomain A] [CommRing T] [IsDomain T]
    [Algebra A T] [Module.Finite A T] (ha : Function.Injective (algebraMap A T))
    (i : A →+* B) (hi : Function.Injective i) (hb : ∀ x, ‖i x‖ ≤ 1) :
    ∃ j : T →+* B, (∀ x, ‖j x‖ ≤ 1) ∧ ∀ x : A, j (algebraMap A T x) = i x := by
  let : Algebra A B := i.toAlgebra
  let : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr ha
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  let g : T →ₐ[A] B := IsAlgClosed.lift
  refine ⟨g.toRingHom, fun x => ?_, g.commutes⟩
  let φ : A →+* R := i.codRestrict R (fun a => (integral_iff _).mpr (hb a))
  have hcomp : (algebraMap R B).comp φ = g.toRingHom.comp (algebraMap A T) := by
    ext a
    exact (g.commutes a).symm
  have hx : IsIntegral R (g.toRingHom x) :=
    IsIntegral.map_of_comp_eq φ g.toRingHom hcomp (IsIntegral.of_finite A x)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  rw [← hy]
  exact (integral_iff _).mp y.property

/-- The coefficient ring is the ring of integers in a finite extension of ℚ₂. -/
structure Carrier where
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [dvr : IsDiscreteValuationRing A]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [residue : Finite (IsLocalRing.ResidueField A)]
  [zero : CharZero A]
  two : (2 : A) ∈ IsLocalRing.maximalIdeal A
  i : A →+* B
  injective : Function.Injective i
  bounded : ∀ a, ‖i a‖ ≤ 1

attribute [instance] Carrier.ring Carrier.dom Carrier.dvr Carrier.complete Carrier.residue Carrier.zero

theorem carrier (F : IntermediateField ℚ ℂ) [NumberField F] :
    ∃ C : Carrier, ∀ z ∈ F, IsIntegral ℤ z → ∃ x : C.A, C.i x = ι z := by
  obtain ⟨K,hK,h⟩ := field_lift ι F
  let := Algebra.compHom K (algebraMap ℤ_[2] ℚ_[2])
  let := IsScalarTower.of_algebraMap_eq (R := ℤ_[2]) (S := ℚ_[2]) (A := K) (fun _ => rfl)
  let O := integralClosure ℤ_[2] K
  let := TauCeti.integralClosure.isDiscreteValuationRing ℤ_[2] ℚ_[2] K
  let := TauCeti.integralClosure.isAdicComplete ℤ_[2] ℚ_[2] K
  let := IsIntegralClosure.finite ℤ_[2] ℚ_[2] K O
  have hS : Function.Injective (algebraMap ℤ_[2] O) := by
    intro x y hxy
    apply (algebraMap ℚ_[2] K).injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])
    exact congrArg O.val hxy
  let : IsLocalHom (algebraMap ℤ_[2] O) :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral ℤ_[2] O)).isLocalHom hS
  let : Finite (IsLocalRing.ResidueField O) :=
    IsLocalRing.ResidueField.finite_of_finite (R := ℤ_[2]) inferInstance
  let i := K.val.toRingHom.comp O.val.toRingHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hb : ∀ x, ‖i x‖ ≤ 1 := by
    intro x
    have hx : IsIntegral ℤ_[2] (x : K) := (mem_integralClosure_iff _ _).mp x.property
    have hx' : IsIntegral R (i x) :=
      IsIntegral.map_of_comp_eq (PadicComplex.integralCoefficientMap 2) K.val.toRingHom rfl hx
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
    rw [← hy]
    exact (integral_iff _).mp y.property
  have htwo : (2 : O) ∈ IsLocalRing.maximalIdeal O := by
    have h2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      simp
    rw [← IsLocalRing.maximalIdeal_comap (algebraMap ℤ_[2] O), Ideal.mem_comap, map_ofNat] at h2
    exact h2
  refine ⟨{ A := O, i := i, two := htwo, injective := hi, bounded := hb }, fun z hz hZ => ?_⟩
  let y : K := ⟨_, h z hz⟩
  have hy : IsIntegral ℤ y := by
    rw [← isIntegral_algebraMap_iff (B := B)]
    exact IsIntegral.map_of_comp_eq (RingHom.id ℤ) ι (by ext; simp) hZ
  have hy' : IsIntegral ℤ_[2] y := hy.tower_top
  exact ⟨(⟨y,(mem_integralClosure_iff _ _).mpr hy'⟩ : O), rfl⟩

/-- The relevant coefficients and character values share a single
complete discrete valuation ring with finite residue field. -/
theorem lift_coefficients (M : ℕ) [NeZero M] (g : Newform M 2) :
    ∃ (C : Carrier) (b e : ℕ → C.A), ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      C.i (b p) = ι ((UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p) ∧
      C.i (e p) = ι ((MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p) := by
  let := numberField_CoefficientField g (by decide)
  obtain ⟨C, hC⟩ := carrier ι (CoefficientField g)
  have h : ∀ p : ℕ, ∃ b e : C.A, p.Prime → ¬ p ∣ M →
      C.i b = ι ((UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p) ∧
      C.i e = ι ((MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p) := by
    intro p
    by_cases hg : p.Prime ∧ ¬ p ∣ M
    · let u := ZMod.unitOfCoprime p (hg.1.coprime_iff_not_dvd.mpr hg.2)
      obtain ⟨b,hb⟩ := hC _ (coeff_mem_CoefficientField g ⟨p,hg.1.pos⟩)
        (g.isIntegral_qExpansion_coeff (by decide) p)
      obtain ⟨e,he⟩ := hC _ (char_mem_CoefficientField g u) (g.χ.isIntegral_coe_apply u)
      refine ⟨b,e,fun _ _ => ⟨hb, ?_⟩⟩
      change C.i e = ι ((MulChar.ofUnitHom g.χ) (u : ZMod M))
      rw [MulChar.ofUnitHom_coe]
      exact he
    · exact ⟨0,0,fun hp hm => (hg ⟨hp,hm⟩).elim⟩
  choose b e he using h
  exact ⟨C,b,e,he⟩

end PrimeTwists.Aux
