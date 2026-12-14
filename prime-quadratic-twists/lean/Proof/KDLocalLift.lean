import Mathlib
import PrimeTwists.Tate
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.NumberTheory.LocalField.GaloisAction

/-!
# Extending decomposition-group elements to a completion

Take the closure of the graph of the prescribed action on the global
algebraic closure. Density of the global field makes this an algebra over
the completion. Compatibility with integrality excludes the idempotent
(0,1), hence the first projection of the graph remains injective. The
second projection gives an embedding, which lifts by normality.
-/

noncomputable section

namespace PrimeTwists.Descent

open ValuativeRel IsDedekindDomain NumberField

section Graph

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Normal F L]

private theorem extend_graph (A : Subalgebra F (L × L)) (ha : ((0, 1) : L × L) ∉ A) :
    ∃ g : Gal(L/F), ∀ z ∈ A, g z.1 = z.2 := by
  let i := (AlgHom.fst F L L).comp A.val
  let j := (AlgHom.snd F L L).comp A.val
  have hi : Function.Injective i := by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    change j x = j y
    by_contra hne
    have hinv : (j (x-y))⁻¹ ∈ j.range :=
      j.range.inv_mem_of_algebraic (x := j.rangeRestrict (x-y))
        (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨b, hb⟩ := hinv
    change j b = (j (x-y))⁻¹ at hb
    have he : (↑((x-y)*b) : L × L) = (0,1) := by
      apply Prod.ext
      · change i ((x-y)*b) = 0
        rw [map_mul, map_sub, hxy, sub_self, zero_mul]
      · change j ((x-y)*b) = 1
        rw [map_mul, hb, mul_inv_cancel₀]
        rw [map_sub]
        exact sub_ne_zero.mpr hne
    exact ha (he ▸ ((x-y)*b).property)
  let D := i.range.toIntermediateField (fun x hx ↦
    i.range.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic _))
  let e := AlgEquiv.ofInjective i hi
  let f : D →ₐ[F] L := j.comp e.symm.toAlgHom
  refine ⟨AlgEquiv.ofBijective (f.liftNormal L)
    (Algebra.IsAlgebraic.algHom_bijective _), fun z hz ↦ ?_⟩
  let x : A := ⟨z, hz⟩
  refine (f.liftNormal_commutes L (e x)).trans ?_
  change j (e.symm (e x)) = j x
  rw [AlgEquiv.symm_apply_apply]

end Graph


section Local

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L]
  [Algebra F L] [ValuativeExtension F L] [Normal F L]
  [Algebra ℚ F] [Algebra ℚ L] [IsScalarTower ℚ F L]

/-- A compatible automorphism on a global algebraic closure extends across
the dense base-field inclusion into a normal local algebraic extension. -/
theorem local_lift_of_dense (hd : DenseRange (algebraMap ℚ F)) (ι : Tate.K →ₐ[ℚ] L)
    (σ : GQ) (h : ∀ x, valuation L (ι x) ≤ 1 → valuation L (ι (σ x)) ≤ 1) :
    ∃ g : Gal(L/F), ∀ x, g (ι x) = ι (σ x) := by
  let := TauCeti.algebraicExtensionNormedFieldTopology F L
  have hv := TauCeti.algebraicExtension_isValuativeTopology F L
  rw [TauCeti.algebraicExtensionValuativeRel_eq F L] at hv
  let p : Tate.K →+* L × L := ι.toRingHom.prod (ι.comp σ.toAlgHom).toRingHom
  let T : Subring (L × L) := p.range.topologicalClosure
  have diag (a : F) : algebraMap F (L × L) a ∈ T := by
    have hc := TauCeti.continuous_algebraMap_of_valuativeExtension F L
    refine hd.induction_on (p := fun b ↦ (algebraMap F L b, algebraMap F L b) ∈ T)
      a (p.range.isClosed_topologicalClosure.preimage (hc.prodMk hc)) (fun r ↦ ?_)
    apply p.range.le_topologicalClosure
    refine ⟨algebraMap ℚ Tate.K r, ?_⟩
    change (ι (algebraMap ℚ Tate.K r), ι (σ (algebraMap ℚ Tate.K r))) = _
    rw [AlgEquiv.commutes, ι.commutes, IsScalarTower.algebraMap_apply ℚ F L]
  let A : Subalgebra F (L × L) := { T.toSubsemiring with algebraMap_mem' := diag }
  have ha : ((0,1) : L × L) ∉ A := by
    intro he
    obtain ⟨u, hu⟩ := Valuation.IsNontrivial.exists_one_lt (v := valuation F)
    have hu' : algebraMap F L u ∉ 𝒪[L] := by
      rw [Valuation.mem_integer_iff]
      intro huL
      rw [← map_one (valuation L), ← map_one (algebraMap F L),
        ← (valuation L).vle_iff_le, ValuativeExtension.vle_iff_vle,
        (valuation F).vle_iff_le, map_one] at huL
      exact hu.not_ge huL
    have ht : ((0,algebraMap F L u) : L × L) ∈ T := by
      have hab : (algebraMap F L u, algebraMap F L u) * ((0,1) : L × L) ∈ T :=
        T.mul_mem (diag u) he
      simpa using hab
    have hcl : ((0,algebraMap F L u) : L × L) ∈ closure (p.range : Set (L × L)) := ht
    have ho : IsOpen ((𝒪[L] : Set L) ×ˢ (𝒪[L] : Set L)ᶜ) :=
      Valuation.isOpen_integer.prod Valuation.isClosed_integer.isOpen_compl
    obtain ⟨_, ⟨h₁, h₂⟩, x, rfl⟩ := mem_closure_iff.mp hcl _ ho ⟨zero_mem _, hu'⟩
    exact h₂ (h x h₁)
  obtain ⟨g, hg⟩ := extend_graph A ha
  exact ⟨g, fun x ↦ hg (p x) (p.range.le_topologicalClosure ⟨x,rfl⟩)⟩

end Local

#print axioms local_lift_of_dense


section Adic

variable {v : HeightOneSpectrum (𝓞 ℚ)}
local notation "Fᵥ" => v.adicCompletion ℚ
local notation "Ω" => AlgebraicClosure Fᵥ

/-- Every global automorphism preserving the valuation subring selected
by ι is the restriction of a local Galois automorphism. -/
theorem local_lift [ValuativeRel Ω] [ValuativeExtension Fᵥ Ω]
    (ι : Tate.K →ₐ[ℚ] Ω) (σ : GQ)
    (h : ∀ x, valuation Ω (ι x) ≤ 1 ↔ valuation Ω (ι (σ x)) ≤ 1) :
    ∃ g : Gal(Ω/Fᵥ), ∀ x, g (ι x) = ι (σ x) := by
  refine local_lift_of_dense (F := Fᵥ) ?_ ι σ fun x ↦ (h x).mp
  -- The two ℚ-algebras from the completion and rational casts agree.
  convert v.denseRange_algebraMap ℚ using 1
  exact congrArg DFunLike.coe (Subsingleton.elim _ _)

end Adic

#print axioms local_lift

end PrimeTwists.Descent
