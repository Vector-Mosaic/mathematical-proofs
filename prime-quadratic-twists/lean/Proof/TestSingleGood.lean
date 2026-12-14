import TestSingleRam

/-!
# Inertia on a packet at a prime dividing exactly one factor
-/

noncomputable section
namespace PrimeTwists.Witness
open Descent Canonical TwistCoefficients TauCeti WeierstrassCurve
  ValuativeRel IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical WeierstrassCurve NumberField

private def changeCoeff {K : Type} [Field K] (W : WeierstrassCurve K) (C : VariableChange K) :
    W.PointCoeff ≃+ (C • W).PointCoeff :=
  (W.pointCoeffEquiv.symm.trans (W.pointEquivVariableChange (SeparableClosure K) C).symm).trans
    (C • W).pointCoeffEquiv

private theorem changeCoeff_smul {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (σ : AbsoluteGaloisGroup K) (P : W.PointCoeff) :
    changeCoeff W C (σ • P) = σ • changeCoeff W C P := by
  unfold changeCoeff
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.trans_apply, pointCoeffEquiv_symm_smul, smul_pointCoeffEquiv]
  apply congrArg (C • W).pointCoeffEquiv
  exact (map_pointEquivVariableChange_symm W (SeparableClosure K) C σ.toAlgHom
    (W.pointCoeffEquiv.symm P)).symm

private theorem inertia_after_change {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) (C : VariableChange K)
    (h : (C • W).HasGoodReduction 𝒪[K]) (hm : (2 : 𝓀[K]) ≠ 0)
    (σ : Gal(AlgebraicClosure K/K)) (hσ : σ ∈ inertiaSubgroup K)
    (Q : W.PointCoeff) (hQ : (4 : ℕ) • Q = 0) :
    absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  have := h.toIsMinimal
  have : (integralModel 𝒪[K] (C • W)).IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ _ _).mp h⟩
  have h4 : ((4 : ℕ) : 𝓀[K]) ≠ 0 := by
    rw [show 4 = 2*2 by decide, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero hm hm
  have h' : (4 : ℕ) • changeCoeff W C Q = (C • W).basePointCoeff 0 := by
    rw [← map_nsmul, hQ, map_zero, map_zero]
  apply (changeCoeff W C).injective
  rw [changeCoeff_smul]
  exact smul_pointCoeff_eq_self_of_mem_inertiaSubgroup h4 h' hσ

attribute [-instance] DivisionRing.toRatAlgebra in
section
variable {B : ShortCurve}
private theorem inertia_good (v : HeightOneSpectrum (𝓞 ℚ))
    (hodd : Ideal.absNorm v.asIdeal ≠ 2) (hgood : ¬ Ideal.absNorm v.asIdeal ∣ conductor B)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (σ : AbsoluteGaloisGroup (v.adicCompletion ℚ)) (hσ : σ ∈ sepInertia (v.adicCompletion ℚ))
    (Q : Tate.Points B.model) (hQ : (4 : ℕ) • Q = 0) :
    Tate.act B.model (loc τ σ) Q = Q := by
  let L := v.adicCompletion ℚ
  let W : WeierstrassCurve L := B.model⁄L
  have hm : (2 : 𝓀[L]) ≠ 0 := by
    have hc : Nat.card 𝓀[L] = Ideal.absNorm v.asIdeal := by
      rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
      exact Nat.card_congr (v.residueFieldEquivAdicCompletion (K := ℚ)).symm.toEquiv
    have hnot : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ (2 : ℤ) := by
      rw [Int.natCast_dvd]
      exact fun e => hodd ((Nat.prime_dvd_prime_iff_eq (prime_norm v) Nat.prime_two).mp e)
    simpa using (prime_field_cast_zero_iff (prime_norm v) hc 2).not.mpr hnot
  have hh : (W.minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) :=
    not_not.mp ((prime_dvd_conductor_iff_bad B v).not.mp hgood)
  obtain ⟨C,hC⟩ := W.exists_smul_eq_minimal (v.adicCompletionIntegers ℚ)
  rw [← hC] at hh
  let _ : Algebra (v.adicCompletionIntegers ℚ) 𝒪[L] := (v.integerEquivAdicCompletionIntegers (K := ℚ)).symm.toRingHom.toAlgebra
  have hg : (C • W).HasGoodReduction 𝒪[L] := by
    have h := HasGoodReduction.baseChange (v.adicCompletionIntegers ℚ) 𝒪[L] (L := L) (by ext; rfl) hh
    rwa [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id] at h
  obtain ⟨s,hs,rfl⟩ := hσ
  apply locPoint_injective B.model τ
  rw [locPoint_act]
  exact inertia_after_change W C hg hm s hs _ (by rw [← map_nsmul,hQ,map_zero])

/-- One element fixing the given four-torsion point and reversing precisely the
first of the two signs. This does not require that the original short model
itself be integral at the selected place. -/
theorem inertia_sign {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)
    (hs : Squarefree D) (hbig : 1 < D.natAbs) (hc : D.natAbs.Coprime d.natAbs)
    (ha : D.natAbs.Coprime (8 * conductor B))
    (Q : Tate.Points B.model) (hQ : (4 : ℕ) • Q = 0) :
    ∃ g : GQ, Tate.act B.model g Q = Q ∧ qD.χ g = -1 ∧ qd.χ g = 1 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hbig.ne'
  have hi := hp.coprime_iff_not_dvd.mp (ha.of_dvd_left hd)
  have h₂ : p ≠ 2 := fun h => hi (dvd_mul_of_dvd_left (by rw [h]; decide) _)
  have hn : ¬ p ∣ conductor B := fun h => hi (dvd_mul_of_dvd_right h _)
  obtain ⟨v,hv⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), (primesEquiv v).1 = p :=
    ⟨primesEquiv.symm ⟨p,hp⟩, congrArg Subtype.val (primesEquiv.apply_symm_apply _)⟩
  subst p
  let : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  obtain ⟨τ,hτ⟩ := places
  obtain ⟨_,hir,hr⟩ := hτ v
  obtain ⟨σ,hσ,a,hns,hg⟩ := hr h₂
  refine ⟨loc (τ v) σ,inertia_good v ?_ ?_ (τ v) σ hσ Q hQ,?_⟩
  · rw [absNorm_asIdeal]
    exact h₂
  · rw [absNorm_asIdeal]
    exact hn
  · exact inertia_split _ (TateReduction.valuation_prime _) h₂ _ (hir σ hσ)
      qD qd hs hd (hc.of_dvd_left hd) a hns hg

end
#print axioms inertia_sign
end PrimeTwists.Witness
