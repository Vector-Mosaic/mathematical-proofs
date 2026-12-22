import WitnessCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-! Local Kummer volume at every finite prime.
The correction at two is the order of the integer ring modulo doubling. -/

noncomputable section
open WeierstrassCurve IsDedekindDomain
open scoped Classical WeierstrassCurve
namespace TwoMarked.Witness

lemma padic_factor (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(2 : ℤ_[p])}) = if p = 2 then 2 else 1 := by
  split
  · rename_i h
    subst p
    rw [show (2 : ℤ_[2]) = (↑(2 : ℕ) : ℤ_[2]) by norm_num,← PadicInt.maximalIdeal_eq_span_p]
    exact (Nat.card_congr (PadicInt.residueField (p := 2)).toEquiv).trans (by simp)
  · rename_i h
    have hu : IsUnit (2 : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff,← PadicInt.norm_coe]
      have hc := (Nat.coprime_primes hp.out Nat.prime_two).mpr h
      rw [show (2 : ℤ_[p]) = (↑(2 : ℕ) : ℤ_[p]) by norm_num,PadicInt.coe_natCast]
      exact Padic.norm_natCast_eq_one_iff.mpr hc
    have : Subsingleton (ℤ_[p] ⧸ Ideal.span {(2 : ℤ_[p])}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

lemma place_factor (p : ℕ) [hp : Fact p.Prime] :
    let O := (place p).adicCompletionIntegers ℚ
    Nat.card (O ⧸ Ideal.span {(2 : O)}) = if p = 2 then 2 else 1 := by
  let O := (place p).adicCompletionIntegers ℚ
  let intAlg : Algebra ℤ ((place p).adicCompletionIntegers ℚ) :=
    Ring.toIntAlgebra ((place p).adicCompletionIntegers ℚ)
  let e : ℤ_[p] ≃+* O :=
    @AlgEquiv.toRingEquiv _ _ _ _ _ _ _ intAlg
      (@ContinuousAlgEquiv.toAlgEquiv _ _ _ _ _ _ _ _ _ intAlg (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p,hp.out⟩))
  have he : Ideal.span {(2 : O)} = Ideal.map (e : ℤ_[p] →+* O) (Ideal.span {(2 : ℤ_[p])}) := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ e he).symm.toEquiv).trans (padic_factor p)

lemma equivalent_points {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (e : F ≃+* K) :
    Nonempty (W.toAffine.Point ≃+ (W.map e.toRingHom).toAffine.Point) := by
  let f := e.toRingHom
  let g : W.toAffine.Point →+ (W.map f).toAffine.Point :=
    { toFun := Affine.Point.mapAlong f e.injective
      map_zero' := Affine.Point.mapAlong_zero _ _
      map_add' := Affine.Point.mapAlong_add _ _ }
  exact ⟨AddEquiv.ofBijective g
    ⟨Affine.Point.mapAlong_injective f e.injective,Affine.Point.mapAlong_surjective f e.injective e.surjective⟩⟩

lemma torsion_equiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    Nat.card (Submodule.torsionBy ℤ G 2) = Nat.card (Submodule.torsionBy ℤ H 2) :=
  Nat.card_congr (e.torsionByCongr 2).toEquiv

lemma place_formula (p : ℕ) [Fact p.Prime]
    (V : WeierstrassCurve ((place p).adicCompletion ℚ)) [V.IsElliptic] :
    let G := V.toAffine.Point
    let D := (nsmulAddMonoidHom (α := G) 2).range
    D.index ≠ 0 ∧ D.index = Nat.card (Submodule.torsionBy ℤ G 2) * (if p = 2 then 2 else 1) := by
  have : Finite (ℤ ⧸ (place p).asIdeal) := place_finite p
  refine ⟨(V.finiteIndex_range_nsmul (place p) (n := 2) (by norm_num)).index_ne_zero,?_⟩
  rw [V.index_range_nsmul_eq_natCard_torsionBy_mul (place p) (n := 2) (by norm_num),
    Nat.cast_ofNat, Nat.cast_ofNat]
  exact congrArg (_ * ·) (place_factor p)

theorem local_formula (p : ℕ) [hp : Fact p.Prime] (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] :
    let G := W.toAffine.Point
    let D := (nsmulAddMonoidHom (α := G) 2).range
    Finite (G ⧸ D) ∧ Finite (Submodule.torsionBy ℤ G 2) ∧
      Nat.card (G ⧸ D) = Nat.card (Submodule.torsionBy ℤ G 2) * (if p = 2 then 2 else 1) := by
  let ratAlg : Algebra ℚ ((place p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ (place p)
  let e : ℚ_[p] ≃+* ((place p).adicCompletion ℚ) :=
    @AlgEquiv.toRingEquiv _ _ _ _ _ _ _ ratAlg
      (@ContinuousAlgEquiv.toAlgEquiv _ _ _ _ _ _ _ _ _ ratAlg (Padic.adicCompletionEquiv ℤ ⟨p,hp.out⟩))
  obtain ⟨i⟩ := equivalent_points W e
  obtain ⟨hf,he⟩ := place_formula p (W.map e.toRingHom)
  rw [← index_doubles i] at hf he
  rw [← torsion_equiv i] at he
  exact ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mp (AddSubgroup.finiteIndex_iff.mpr hf),
    W.finite_torsionBy (by decide),he⟩

#print axioms local_formula
end TwoMarked.Witness
