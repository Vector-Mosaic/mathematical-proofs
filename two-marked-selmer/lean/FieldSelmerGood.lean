import FieldSelmerCharacter
noncomputable section
open scoped Classical NumberField AdicCompletionExtension
open NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology WeierstrassCurve ValuativeRel
namespace TwoMarked.FieldSelmer

variable (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve ℤ)

abbrev badN (A : WeierstrassCurve ℤ) := 2 * A.Δ.natAbs

abbrev places := HeightOneSpectrum (𝓞 K)

theorem good (v : places K) (hv : v ∉ support K (badN E)) :
    ∃ _ : WeierstrassCurve.IsIntegral 𝒪[v.adicCompletion K]
        (((E⁄ℚ)⁄K)⁄(v.adicCompletion K)),
      (integralModel 𝒪[v.adicCompletion K] (((E⁄ℚ)⁄K)⁄(v.adicCompletion K))).IsElliptic := by
  have hΔ : (E.Δ : 𝓞 K) ∉ v.asIdeal := by
    intro h
    apply hv
    change ((2 * E.Δ.natAbs : ℕ) : 𝓞 K) ∈ v.asIdeal
    rw [Nat.cast_mul]
    apply v.asIdeal.mul_mem_left
    rcases E.Δ.natAbs_eq with e|e
    · rwa [e, Int.cast_natCast] at h
    · rw [e,Int.cast_neg,Int.cast_natCast] at h
      exact neg_mem_iff.mp h
  let L := v.adicCompletion K
  have eq : (E⁄𝒪[L])⁄L = ((E⁄ℚ)⁄K)⁄L := by
    simp only [baseChange, map_map]
    exact congrArg E.map (RingHom.ext_int _ _)
  have hi : WeierstrassCurve.IsIntegral 𝒪[L] (((E⁄ℚ)⁄K)⁄L) := by
    rw [← eq]
    infer_instance
  refine ⟨hi,?_⟩
  rw [isElliptic_iff]
  apply (isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 K) v
    (x := ((E⁄ℚ)⁄K).Δ) (by rw [integralModel_Δ_eq, baseChange, map_Δ])).mpr
  have h := (v.valuation_eq_one_iff_notMem (K := K)).mpr hΔ
  simpa only [baseChange, map_Δ, map_intCast, eq_intCast] using h

abbrev localEmb (v : places K) :
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) :=
  IsSepClosed.lift

abbrev embeddings := (v : places K) →
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)

attribute [-instance] DivisionRing.toRatAlgebra in
section
attribute [local instance 10] DivisionRing.toRatAlgebra

theorem kummer_mem (τ : embeddings ℚ) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    [hE : (E⁄ℚ).IsElliptic] (T : torsion K ((E⁄ℚ)⁄K))
    {c : H1 (AbsoluteGaloisGroup ℚ) ((E⁄ℚ).TorsionCoeff 2)}
    (hc : c ∈ (E⁄ℚ).selmerGroup τ 2) :
    character K (E⁄ℚ) σ T c ∈
      unramifiedOutsideKummerCohomology (localEmb K) (support K (badN E)) 2 := by
  have ht : ∀ v ∉ support K (badN E), ((2 : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    intro v hv h
    apply hv
    change ((2 * E.Δ.natAbs : ℕ) : 𝓞 K) ∈ v.asIdeal
    rw [Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ h
  have hr : (E⁄ℚ).torsionRes (iso K σ) 2 c ∈ ((E⁄ℚ)⁄K).selmerGroup (localEmb K) 2 :=
    (E⁄ℚ).torsionRes_mem_selmerGroup (iso K σ) τ (localEmb K)
      (fun v => v.under (𝓞 ℚ)) hc
  exact explicitCoeff1_weilPairingCoeff_mem_unramifiedOutsideKummerCohomology
    (by norm_num : IsUnit ((2 : ℕ) : K)) T
    (selmerGroup_le_unramifiedOutsideTorsionCohomology (good K E) ht hr)

theorem cohomology_bound (τ : embeddings ℚ) [hE : (E⁄ℚ).IsElliptic]
    (hΔ : E.Δ ≠ 0) (hd : Module.finrank ℚ K = 3)
    (hQ : ∀ T : torsion ℚ (E⁄ℚ), T = 0)
    {T : torsion K ((E⁄ℚ)⁄K)} (hne : T ≠ 0) :
    Nat.card ((E⁄ℚ).selmerGroup τ 2) ≤
      2 ^ (3 * (1+(badN E).primeFactors.card)) * h₂ K := by
  have hn : badN E ≠ 0 := Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hΔ)
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let f : (E⁄ℚ).selmerGroup τ 2 →
      unramifiedOutsideKummerCohomology (localEmb K) (support K (badN E)) 2 :=
    fun c => ⟨_,kummer_mem K E τ σ T c.property⟩
  have hi : Function.Injective f := by
    intro a b e
    exact Subtype.ext (character_injective K (E⁄ℚ) σ hd hQ hne (congrArg Subtype.val e))
  have : Finite (unramifiedOutsideKummerCohomology (localEmb K) (support K (badN E)) 2) :=
    finite_unramifiedOutsideKummerCohomology (support_bound K hn).1 (by norm_num)
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  rw [← hd]
  exact kummer_order K (localEmb K) hn (Nat.dvd_mul_right _ _)

end
end TwoMarked.FieldSelmer

#print axioms TwoMarked.FieldSelmer.cohomology_bound
