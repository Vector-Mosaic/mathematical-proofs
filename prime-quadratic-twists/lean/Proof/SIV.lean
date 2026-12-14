import KDPlaces
import KDInr

/-!
# A valuation bound for elements fixed by inertia

The element generates a finite unramified extension of the local field.
In this extension the residue prime still generates the maximal ideal.
An element of norm greater than one therefore has inverse divisible by
the residue prime.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent TauCeti ValuativeRel NumberField IsDedekindDomain


section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {q : ℕ}

private theorem uniformizer_loss (hπ : Irreducible (q : 𝒪[F]))
    (x : F) (hx : 1 < valuation F x) : 1 ≤ valuation F (q * x : F) := by
  have h₀ : 0 < valuation F x := zero_lt_one.trans hx
  have hy : valuation F x⁻¹ < 1 := by
    rw [Valuation.map_inv, inv_lt_one₀ h₀]
    exact hx
  let y : 𝒪[F] := ⟨x⁻¹, hy.le⟩
  have hm : y ∈ IsLocalRing.maximalIdeal 𝒪[F] ^ 1 := by
    rw [pow_one]
    exact (Valuation.mem_maximalIdeal_iff F (valuation F)).mpr hy
  have he := (Set.ext_iff.mp
    (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation F) 1) y).mp hm
  change valuation F x⁻¹ ≤ valuation F ((q : 𝒪[F]) : F)^1 at he
  rw [Valuation.map_inv, pow_one, Subring.coe_natCast] at he
  rw [map_mul]
  exact (inv_le_iff_one_le_mul₀ h₀).mp he

private theorem local_inr_loss [CharZero F] (hπ : Irreducible (q : 𝒪[F]))
    (x : AlgebraicClosure F)
    (hfix : ∀ g : Gal(AlgebraicClosure F/F), g ∈ inertiaSubgroup F → g x = x)
    (hx : 1 < valuation (AlgebraicClosure F) x) :
    1 ≤ valuation (AlgebraicClosure F) (q * x : AlgebraicClosure F) := by
  let L := IntermediateField.adjoin F {x}
  have : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := finiteIntermediateFieldValuativeRel F (AlgebraicClosure F) L
  let := finiteIntermediateFieldTopology F (AlgebraicClosure F) L
  have := finiteIntermediateField_isNonarchimedeanLocalField F (AlgebraicClosure F) L
  have := finiteIntermediateField_valuativeExtension F (AlgebraicClosure F) L
  have : ValuativeExtension L (AlgebraicClosure F) :=
    ValuativeExtension.of_isScalarTower (K := F)
  have : IsUnramified F L := by
    apply (inertiaSubgroup_le_fixingSubgroup_iff L).mp
    rw [show L = IntermediateField.adjoin F {x} from rfl,
      IntermediateField.fixingSubgroup_adjoin_simple]
    exact fun g hg => hfix g hg
  have hπ' := IsUnramified.irreducible_algebraMap (L := L) hπ
  rw [map_natCast] at hπ'
  let a : L := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have ha : 1 < valuation L a :=
    lt_of_not_ge fun h => hx.not_ge
      ((ValuativeExtension.valuation_algebraMap_le_one_iff (B := AlgebraicClosure F) a).mpr h)
  have h := (ValuativeExtension.valuation_algebraMap_lt_one_iff (B := AlgebraicClosure F)
    (q * a : L)).not.mpr (not_lt.mpr (uniformizer_loss hπ' a ha))
  rw [map_mul, map_natCast] at h
  exact le_of_not_gt h

end Local


private theorem completion_uniformizer (v : HeightOneSpectrum (𝓞 ℚ)) :
    Irreducible ((Rat.HeightOneSpectrum.primesEquiv v).1 : 𝒪[v.adicCompletion ℚ]) := by
  let q := (Rat.HeightOneSpectrum.primesEquiv v).1
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
  let _ : Algebra ℚ_[q] (v.adicCompletion ℚ) := e.toRingHom.toAlgebra
  have : Module.Finite ℚ_[q] (v.adicCompletion ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ_[q] (v.adicCompletion ℚ)) e.surjective
  have : ValuativeExtension ℚ_[q] (v.adicCompletion ℚ) :=
    ValuativeExtension.of_continuous_algebraMap e.continuous
  let e' : ℚ_[q] ≃ₐ[ℚ_[q]] (v.adicCompletion ℚ) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl)
  simpa only [map_natCast] using (Padic.irreducible_natCast_self q).map e'.integerRingEquiv

/-- An inertia-fixed element outside the valuation ring has norm at least
the inverse of the norm of q, at the chosen place above q. -/
theorem inr_loss {q : ℕ} [Fact q.Prime] (x : Tate.K)
    (hfix : ∀ g : GQ, Inr q g → g x = x) (hx : 1 < TateReduction.valuation q x) :
    1 ≤ TateReduction.valuation q (q * x : Tate.K) := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, Fact.out⟩
  have hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = q :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨q, Fact.out⟩)
  let F := v.adicCompletion ℚ
  let Ω := AlgebraicClosure F
  obtain ⟨τ, hle, hlt⟩ := exists_loc_ι v (TateReduction.valuation q)
    (by rw [hv]; exact TateReduction.valuation_prime q)
  have hs (g : Gal(Ω/F)) (hg : g ∈ inertiaSubgroup F) : g (loc_ι τ x) = loc_ι τ x := by
    let σ := absoluteGaloisGroupRestrictEquiv F g
    have hσ : σ ∈ sepInertia F := ⟨g, hg, rfl⟩
    have hi : Inr q (loc τ σ) := fun y hy =>
      (hlt _).mp (loc_inertia τ σ hσ y ((hle y).mpr hy))
    exact (loc_ι_act τ g x).symm.trans (congrArg (loc_ι τ) (hfix _ hi))
  have hπ := completion_uniformizer v
  rw [hv] at hπ
  have hh := local_inr_loss hπ (loc_ι τ x) hs
    (lt_of_not_ge fun h => hx.not_ge ((hle x).mp h))
  refine le_of_not_gt fun h => hh.not_gt ?_
  have h' := (hlt _).mpr h
  rwa [map_mul, map_natCast] at h'

#print axioms inr_loss


/-- The inverse-norm form for any representative of the same place.
The inertia group is defined using the distinguished valuation. -/
theorem inr_inv_le {q : ℕ} [Fact q.Prime] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation Tate.K Γ} (hv : v.IsEquiv (TateReduction.valuation q))
    (x : Tate.K) (hfix : ∀ g : GQ, Inr q g → g x = x) (hx : 1 < v x) :
    (v (q : Tate.K))⁻¹ ≤ v x := by
  have hx' : 1 < TateReduction.valuation q x :=
    lt_of_not_ge fun h => hx.not_ge (hv.le_one_iff_le_one.mpr h)
  have hm : 1 ≤ v (q * x : Tate.K) :=
    le_of_not_gt fun h => (inr_loss x hfix hx').not_gt (hv.lt_one_iff_lt_one.mp h)
  have hq : 0 < v (q : Tate.K) :=
    pos_of_ne_zero ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
  rw [map_mul, mul_comm] at hm
  exact (inv_le_iff_one_le_mul₀ hq).mpr hm

#print axioms inr_inv_le

end PrimeTwists.ShaProof
