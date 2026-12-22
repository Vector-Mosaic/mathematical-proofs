import GeometricSievePolynomial

/-!
# A prime over the generic integral section gives a geometric point

For a fixed integer parameter u the prime ideal of its characteristic
zero values consists of the polynomials vanishing at u. If a prime of
the equation locus lies over this prime, a solution over the algebraic
closure of the rationals exists by the weak Nullstellensatz.
-/

noncomputable section
open MvPolynomial
open scoped Classical

namespace TwoMarked.IncidenceLift

variable {σ τ : Type}

abbrev includeBase (σ τ : Type) : MvPolynomial σ ℤ →+* MvPolynomial (σ ⊕ τ) ℤ :=
  (rename Sum.inl).toRingHom

def sectionAt (u : σ → ℤ) : PrimeSpectrum (MvPolynomial σ ℤ) :=
  ⟨RingHom.ker (eval u), RingHom.ker_isPrime _⟩

def reductionAt (u : σ → ℤ) (p : ℕ) [Fact p.Prime] :
    PrimeSpectrum (MvPolynomial σ ℤ) :=
  ⟨RingHom.ker ((Int.castRingHom (ZMod p)).comp (eval u)), RingHom.ker_isPrime _⟩

def imageOf (f : Finset (MvPolynomial (σ ⊕ τ) ℤ)) :
    Set (PrimeSpectrum (MvPolynomial σ ℤ)) :=
  PrimeSpectrum.comap (includeBase σ τ) '' PrimeSpectrum.zeroLocus (f : Set _)

theorem projection_constructible [Finite σ] [Finite τ]
    (f : Finset (MvPolynomial (σ ⊕ τ) ℤ)) :
    Topology.IsConstructible (imageOf f) := by
  apply PrimeSpectrum.isConstructible_comap_image
  · apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f:=algebraMap ℤ (MvPolynomial σ ℤ))
    have he : (includeBase σ τ).comp (algebraMap ℤ (MvPolynomial σ ℤ)) =
        algebraMap ℤ (MvPolynomial (σ ⊕ τ) ℤ) := by
      exact Subsingleton.elim _ _
    rw [he]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  rw [← Topology.isConstructible_compl]
  exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl f.finite_toSet).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

private theorem point_over_field [Finite σ] (P : Ideal (MvPolynomial σ ℤ))
    {K : Type} [Field K] [CharZero K] (ψ : MvPolynomial σ ℤ →+* K)
    (hψ : ∀ F, ψ F = 0 ↔ F ∈ P) :
    ∃ x : σ → AlgebraicClosure ℚ, ∀ F ∈ P, aeval x F = 0 := by
  let v := fun i : σ => ψ (X i)
  have hv : (aeval (R:=ℤ) v).toRingHom = ψ := by
    apply ringHom_ext
    · intro c
      simp [show C c = (c : MvPolynomial σ ℤ) from by simp]
    intro i
    exact aeval_X v i
  let I := RingHom.ker (aeval (R:=ℚ) v)
  have hI : I ≠ ⊤ := RingHom.ker_ne_top _
  obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun F hF => ?_⟩
  rw [← aeval_map_algebraMap ℚ, ← mem_vanishingIdeal_singleton_iff, ← hx]
  apply hIM
  apply RingHom.mem_ker.mpr
  rw [aeval_map_algebraMap]
  exact (DFunLike.congr_fun hv F).trans ((hψ F).mpr hF)

/-- Pass from any geometric component of characteristic zero to a
    closed point over the algebraic closure. -/
theorem geometric_point [Finite σ] (P : Ideal (MvPolynomial σ ℤ)) [P.IsPrime]
    (hp : ∀ c : ℤ, (c : MvPolynomial σ ℤ) ∈ P → c = 0) :
    ∃ x : σ → AlgebraicClosure ℚ, ∀ F ∈ P, aeval x F = 0 := by
  let K := FractionRing (MvPolynomial σ ℤ ⧸ P)
  let ψ : MvPolynomial σ ℤ →+* K :=
    (algebraMap _ K).comp (Ideal.Quotient.mk P)
  have hψ (F) : ψ F = 0 ↔ F ∈ P := by
    unfold ψ
    rw [RingHom.comp_apply, ← map_zero (algebraMap (MvPolynomial σ ℤ ⧸ P) K),
      (IsFractionRing.injective (MvPolynomial σ ℤ ⧸ P) K).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let : CharZero K := by
    constructor
    intro a b he
    have hz : ((a:ℤ) - b) = 0 := by
      apply hp
      rw [← hψ, map_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, he, sub_self]
    omega
  exact point_over_field P ψ hψ

theorem solution_of_mem [Finite σ] [Finite τ]
    (f : Finset (MvPolynomial (σ ⊕ τ) ℤ)) (u : σ → ℤ)
    (h : sectionAt u ∈ imageOf f) :
    ∃ x : τ → AlgebraicClosure ℚ, ∀ F ∈ f,
      aeval (Sum.elim (fun i => (u i : AlgebraicClosure ℚ)) x) F = 0 := by
  obtain ⟨P,hP,he⟩ := h
  have hsec (F : MvPolynomial σ ℤ) : includeBase σ τ F ∈ P.asIdeal ↔ eval u F = 0 := by
    change F ∈ (PrimeSpectrum.comap (includeBase σ τ) P).asIdeal ↔ _
    rw [he]
    exact RingHom.mem_ker
  have hc (c : ℤ) (h : (c : MvPolynomial (σ ⊕ τ) ℤ) ∈ P.asIdeal) : c = 0 := by
    simpa using (hsec (c : MvPolynomial σ ℤ)).mp (by rw [map_intCast]; exact h)
  obtain ⟨v,hv⟩ := geometric_point P.asIdeal hc
  have hvu : Sum.elim (fun i => (u i : AlgebraicClosure ℚ)) (v ∘ Sum.inr) = v := by
    funext j
    cases j with
    | inl i =>
      have hp := hv _ ((hsec (X i - (u i: MvPolynomial σ ℤ))).mpr (by simp))
      change aeval v (rename Sum.inl _) = 0 at hp
      rw [aeval_rename, map_sub, aeval_X, map_intCast, sub_eq_zero] at hp
      exact hp.symm
    | inr i => rfl
  refine ⟨v ∘ Sum.inr, ?_⟩
  rw [hvu]
  exact fun F hF => hv F ((PrimeSpectrum.mem_zeroLocus _ _).mp hP hF)

theorem mem_of_solution {p : ℕ} [Fact p.Prime]
    (f : Finset (MvPolynomial (σ ⊕ τ) ℤ)) (u : σ → ℤ)
    (h : ∃ x : τ → ZMod p, ∀ F ∈ f,
      aeval (Sum.elim (fun i => (u i : ZMod p)) x) F = 0) :
    reductionAt u p ∈ imageOf f := by
  obtain ⟨x,hx⟩ := h
  let v := Sum.elim (fun i => (u i : ZMod p)) x
  let φ := (aeval (R:=ℤ) v).toRingHom
  let P : PrimeSpectrum (MvPolynomial (σ ⊕ τ) ℤ) :=
    ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  refine ⟨P, (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun F hF =>
    RingHom.mem_ker.mpr (hx F hF)), PrimeSpectrum.ext ?_⟩
  have he : φ.comp (includeBase σ τ) = (Int.castRingHom (ZMod p)).comp (eval u) := by
    apply ringHom_ext
    · intro c
      rw [show C c = (c : MvPolynomial σ ℤ) from by simp, map_intCast, map_intCast]
    intro i
    rw [RingHom.comp_apply, RingHom.comp_apply, eval_X]
    change aeval v (rename Sum.inl (X i : MvPolynomial σ ℤ)) = _
    rw [aeval_rename,aeval_X]
    rfl
  change RingHom.ker (φ.comp (includeBase σ τ)) = RingHom.ker _
  rw [he]

end TwoMarked.IncidenceLift

#print axioms TwoMarked.IncidenceLift.solution_of_mem
#print axioms TwoMarked.IncidenceLift.mem_of_solution
