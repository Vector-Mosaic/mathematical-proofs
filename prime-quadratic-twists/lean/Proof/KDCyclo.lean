import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Cyclotomic inertia at an odd rational prime

The norm of ζₚ − 1 is the uniformizer p. Its valuation forces the residue
degree of the cyclotomic layer to be one. Lifting finite inertia then gives
an absolute inertia element acting by any prescribed unit on μₚ.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti IsDedekindDomain NumberField ValuativeRel Polynomial
open scoped Classical NumberField


open TauCeti.LocalFieldsRamification

section Local

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The norm of ζₚ − 1 gives total ramification of the p-th cyclotomic layer. -/
private theorem cyclotomic_inertia_eq_top (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] [IsCyclotomicExtension {p} K L]
    (hp : p ≠ 2) (hi : Irreducible (cyclotomic p K)) (hπ : Irreducible (p : 𝒪[K])) :
    lowerRamificationGroup K L 0 = ⊤ := by
  let ζ := IsCyclotomicExtension.zeta p K L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p K L
  have hiζ : IsIntegral 𝒪[K] ζ :=
    ⟨X ^ p - 1, by monicity!; exact NeZero.ne p, by simp [hζ.pow_eq_one]⟩
  let ζ₀ : 𝒪[L] := ⟨ζ, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (ValuativeRel.valuation K)) _).1 hiζ⟩
  have hn : Algebra.norm 𝒪[K] (ζ₀ - 1) = (p : 𝒪[K]) := by
    apply Subtype.ext
    rw [coe_norm_integerRing, AddSubgroupClass.coe_sub, Subring.coe_one]
    have : IsCyclotomicExtension {p ^ (0 + 1)} K L := by
      simpa using (inferInstance : IsCyclotomicExtension {p} K L)
    have hx : Algebra.norm K (ζ - 1) = (p : K) :=
      IsPrimitiveRoot.norm_sub_one_of_prime_ne_two (k := 0) (p := p)
        (by simpa using hζ) (by simpa using hi) hp
    exact hx.trans (map_natCast 𝒪[K].subtype p).symm
  have h := addVal_norm (K := K) (ζ₀ - 1)
  rw [hn, IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_eq_mul] at h
  obtain ⟨hf, _⟩ := mul_eq_one.1 h.symm
  have hf' : inertiaDegree K L = 1 := by exact_mod_cast hf
  apply Subgroup.eq_of_le_of_card_ge le_top
  rw [Subgroup.card_top, natCard_lowerRamificationGroup_zero, IsGalois.card_aut_eq_finrank,
    ← ramificationIndex_mul_inertiaDegree K L, hf', mul_one]

/-- The norm computation makes the full group of cyclotomic automorphisms accessible
from absolute inertia. -/
theorem inertia_cyclotomic_unit [CharZero K] (hp : p ≠ 2)
    (hi : Irreducible (cyclotomic p K)) (hπ : Irreducible (p : 𝒪[K])) (a : (ZMod p)ˣ) :
    ∃ g : Gal(AlgebraicClosure K/K), g ∈ inertiaSubgroup K ∧
      ∀ z : AlgebraicClosure K, z ^ p = 1 → g z = z ^ (a : ZMod p).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) p
  let L := IntermediateField.adjoin K {ζ}
  let : IsCyclotomicExtension {p} K L := hζ.intermediateField_adjoin_isCyclotomicExtension K
  let : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p} K L
  let : IsGalois K L := IsCyclotomicExtension.isGalois {p} K L
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let σ := (IsCyclotomicExtension.autEquivPow L hi).symm a
  have hσ : σ ∈ lowerRamificationGroup K L 0 := by
    rw [cyclotomic_inertia_eq_top L hp hi hπ]
    exact Subgroup.mem_top _
  obtain ⟨g, hg, hres⟩ := exists_mem_inertiaSubgroup_restrictNormal_eq L hσ
  change Gal(AlgebraicClosure K/K) at g
  refine ⟨g, hg, ?_⟩
  let ξ := IsCyclotomicExtension.zeta p K L
  have hξ : IsPrimitiveRoot ξ p := IsCyclotomicExtension.zeta_spec p K L
  have hξ' : IsPrimitiveRoot (ξ : AlgebraicClosure K) p := hξ.map_of_injective L.val.injective
  have he : (IsPrimitiveRoot.autToPow K hξ) σ = a :=
    (IsCyclotomicExtension.autEquivPow_apply L hi σ).symm.trans
      ((IsCyclotomicExtension.autEquivPow L hi).apply_symm_apply a)
  have hs := (IsPrimitiveRoot.autToPow_spec K hξ σ).symm
  rw [he] at hs
  have hgξ : g (ξ : AlgebraicClosure K) = (ξ : AlgebraicClosure K) ^ (a : ZMod p).val := by
    have h := (AlgEquiv.restrictNormal_commutes g L ξ).symm
    rw [hres, hs, map_pow] at h
    exact h
  intro z hz
  obtain ⟨i, _, rfl⟩ := hξ'.eq_pow_of_pow_eq_one hz
  rw [map_pow, hgξ, ← pow_mul, ← pow_mul, mul_comm]

end Local

/-- At the place of ℚ over an odd prime p, inertia realizes every exponent prime to p. -/
theorem adic_inertia_cyclotomic_unit (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = p) (a : (ZMod p)ˣ) :
    ∃ g : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
      g ∈ inertiaSubgroup (v.adicCompletion ℚ) ∧ ∀ z : AlgebraicClosure (v.adicCompletion ℚ),
      z ^ p = 1 → g z = z ^ (a : ZMod p).val := by
  subst p
  let p := (Rat.HeightOneSpectrum.primesEquiv v).1
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
  let _ : Algebra ℚ_[p] (v.adicCompletion ℚ) := e.toRingHom.toAlgebra
  have : Module.Finite ℚ_[p] (v.adicCompletion ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] (v.adicCompletion ℚ)) e.surjective
  have : ValuativeExtension ℚ_[p] (v.adicCompletion ℚ) :=
    ValuativeExtension.of_continuous_algebraMap e.continuous
  let e' : ℚ_[p] ≃ₐ[ℚ_[p]] (v.adicCompletion ℚ) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ ↦ rfl)
  have hi := irreducible_cyclotomic_prime_pow_ratPadic p 1
  rw [pow_one] at hi
  have hi' := hi.map (Polynomial.mapEquiv e'.toRingEquiv)
  change Irreducible (Polynomial.map e'.toRingHom (cyclotomic p ℚ_[p])) at hi'
  rw [map_cyclotomic] at hi'
  have hπ := (Padic.irreducible_natCast_self p).map e'.integerRingEquiv
  rw [map_natCast] at hπ
  exact inertia_cyclotomic_unit hp hi' hπ a

/-- In particular, a single element of inertia acts on all p-th roots of unity
by an exponent that is a nonsquare modulo p. -/
theorem inertia_nonsquare (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = p) :
    ∃ g : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
      g ∈ inertiaSubgroup (v.adicCompletion ℚ) ∧ ∃ a : ZMod p, ¬ IsSquare a ∧
      ∀ z : AlgebraicClosure (v.adicCompletion ℚ), z ^ p = 1 → g z = z ^ a.val := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have ha0 : a ≠ 0 := fun h ↦ ha (h.symm ▸ IsSquare.zero)
  obtain ⟨g, hg, hga⟩ := adic_inertia_cyclotomic_unit v hp hv (Units.mk0 a ha0)
  exact ⟨g, hg, a, ha, hga⟩

#print axioms inertia_cyclotomic_unit
#print axioms adic_inertia_cyclotomic_unit
#print axioms inertia_nonsquare

end PrimeTwists.Descent
