module

public import PrimeTwists.Kummer
public import PrimeTwists.Frobenius
public import PrimeTwists.Density

@[expose] public section

/-!
# Chebotarev for the chosen absolute Frobenius lifts

An open normal subgroup of a Galois group is exactly the kernel of restriction
to a finite Galois subextension. A conjugating automorphism of this subextension
lifts to the whole group. These facts transfer a positive proportion of primes
in a finite Frobenius class to the class used by the Kummer and Hecke arguments.
-/

namespace PrimeTwists

section Restriction

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]

/-- Identify the given open normal subgroup with a restriction kernel. -/
theorem open_normal_restriction_kernel (N : Subgroup Gal(K/k))
    (hN : N.Normal) (ho : IsOpen (N : Set Gal(K/k))) :
    ∃ F : FiniteGaloisIntermediateField k K,
      (AlgEquiv.restrictNormalHom (F := k) (K₁ := K) F).ker = N := by
  let E := IntermediateField.fixedField N
  have hfix : E.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen ho⟩
  have hE := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [hfix]; exact ⟨ho, hN⟩)
  let : FiniteDimensional k E := hE.1
  let : IsGalois k E := hE.2
  exact ⟨.mk E, E.restrictNormalHom_ker.trans hfix⟩

/-- A conjugacy between restrictions lifts to a conjugacy modulo the kernel. -/
theorem conjugate_mod_restriction_kernel (F : FiniteGaloisIntermediateField k K)
    (g σ : Gal(K/k)) (hconj : IsConj (g.restrictNormal F) (σ.restrictNormal F)) :
    ∃ h : Gal(K/k), (h * g * h⁻¹)⁻¹ * σ ∈
      (AlgEquiv.restrictNormalHom (F := k) (K₁ := K) F).ker := by
  let π : Gal(K/k) →* Gal(F/k) := AlgEquiv.restrictNormalHom F
  obtain ⟨y, hy⟩ := isConj_iff.mp hconj
  obtain ⟨h, hh⟩ := AlgEquiv.restrictNormalHom_surjective K y
  change π h = y at hh
  change y * π g * y⁻¹ = π σ at hy
  refine ⟨h, ?_⟩
  change π ((h * g * h⁻¹)⁻¹ * σ) = 1
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, hh, hy, inv_mul_cancel]

end Restriction

open scoped NumberField
open NumberField.Chebotarev Ideal

/-- At an unramified prime the chosen absolute lift and the prescribed finite
Frobenius class give the same Artin symbol, even if the primes upstairs differ. -/
theorem frob_restrict_isConj
    (F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField F]
    (g : Gal(F/ℚ)) {p : ℕ} (hclass : InFrobeniusClass g p) :
    IsConj g ((frob p).restrictNormal F) := by
  obtain ⟨v, hvp, hv⟩ := hclass
  have hp : p.Prime := by
    rw [← hvp, Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  obtain ⟨Q, _, hQ, hσ⟩ := frob_spec p hp F
  have : Q.LiesOver v.asIdeal := by
    rw [Ideal.liesOver_iff, Ideal.under_ringOfIntegers_rat_eq_map, ← hQ.over, Ideal.map_span,
      Set.image_singleton, map_natCast, ← hvp, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
  obtain ⟨hur, hArt⟩ := mem_frobeniusPrimeSet_iff.mp hv
  have hσ' : IsArithFrobAt (𝓞 ℚ) ((frob p).restrictNormal F) Q :=
    (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr hσ
  exact ConjClasses.mk_eq_mk_iff_isConj.mp (hArt.symm.trans
    (NumberField.artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal hur Q _ hσ'))

/-- A single finite Galois extension and conjugacy class suffice for the
prescribed class in the quotient of the absolute Galois group by N. -/
theorem exists_frobenius_class (N : Subgroup GQ) (hN : N.Normal)
    (ho : IsOpen (N : Set GQ)) (g : GQ) :
    ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
      let _ : NumberField F := ⟨⟩
      ∃ g' : Gal(F/ℚ), ∀ p : ℕ, InFrobeniusClass g' p →
        ∃ h : GQ, (h * g * h⁻¹)⁻¹ * frob p ∈ N := by
  obtain ⟨F, hker⟩ := open_normal_restriction_kernel N hN ho
  let : NumberField F := ⟨⟩
  refine ⟨F, g.restrictNormal F, ?_⟩
  intro p hp
  rw [← hker]
  exact conjugate_mod_restriction_kernel F g (frob p) (frob_restrict_isConj F _ hp)

/-- Discarding the prime divisors of M from this class preserves a positive
proportion of the rational primes. -/
theorem absolute_chebotarev {M : ℕ} (hM : M ≠ 0) : Kummer.Chebotarev frob M := by
  intro N hN ho _ g
  obtain ⟨F, g', hg'⟩ := exists_frobenius_class N hN ho g
  let : NumberField F := ⟨⟩
  apply ((primeProportion_frobenius g').erase M.primeFactors).mono
  rintro p hp ⟨hclass, havoid⟩
  exact ⟨hp.coprime_iff_not_dvd.mpr (fun hd =>
    havoid (Nat.mem_primeFactors.mpr ⟨hp, hd, hM⟩)), hg' p hclass⟩

#print axioms open_normal_restriction_kernel
#print axioms frob_restrict_isConj
#print axioms exists_frobenius_class
#print axioms absolute_chebotarev

end PrimeTwists
