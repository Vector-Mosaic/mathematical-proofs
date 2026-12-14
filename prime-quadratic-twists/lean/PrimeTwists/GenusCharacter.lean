module

public import PrimeTwists.OrbitCoefficients
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

@[expose] public section

/-!
# The genus character from the local torsion planes

For an odd fundamental discriminant the local signs in the ideal-isogeny
transport law multiply to the Kronecker character at the norm. The same
identity for signed integers also determines the scalar law of the theta weight.
-/

namespace PrimeTwists

open TauCeti

private theorem prod_jacobi_primeFactors {n : ℕ} (hs : Squarefree n) (a : ℤ) :
    ∏ p ∈ n.primeFactors, jacobiSym a p = jacobiSym a n := by
  have h : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  rw [← Nat.toFinset_factors, List.prod_toFinset _ hs.nodup_primeFactorsList,
    ← jacobiSym.list_prod_right h, Nat.prod_primeFactorsList hs.ne_zero]

variable {D : ℤ} {J : Type*} [Fintype J]

/-- The equality includes negative discriminants, both signs of the input,
even inputs and inputs with common factors. -/
theorem genus_reciprocity (hD : D ≡ 1 [ZMOD 4]) (hs : Squarefree D.natAbs)
    (r : J → ℕ) [∀ j, Fact (r j).Prime] (index : J ≃ ↥D.natAbs.primeFactors)
    (hr : ∀ j, r j = (index j).val) (h : ℤ) :
    (∏ j, legendreSym (r j) h) = kroneckerSym D h := by
  calc
    _ = ∏ j, jacobiSym h (index j).val := by
      apply Finset.prod_congr rfl
      intro j _
      rw [jacobiSym.legendreSym.to_jacobiSym, hr]
    _ = ∏ p : D.natAbs.primeFactors, jacobiSym h p.val :=
      Equiv.prod_comp index (fun p => jacobiSym h p.val)
    _ = jacobiSym h D.natAbs := by
      rw [Finset.prod_coe_sort]
      exact prod_jacobi_primeFactors hs h
    _ = kroneckerSym D h := (kroneckerSym_eq_jacobiSym_natAbs hD h).symm

/-- The ideal sum of the geometric shell can be written with the genus
character of the degree, independently of the enumeration of the primes. -/
theorem ShellData.TorsionShell.genusPoint_eq_kronecker {A U : Type} [AddCommGroup A] [CommGroup U]
    {k : ℕ} (W : ShellData.TorsionShell A U k) (hD : D ≡ 1 [ZMOD 4]) (hs : Squarefree D.natAbs)
    (index : W.J ≃ ↥D.natAbs.primeFactors) (hr : ∀ j, W.r j = (index j).val)
    {I B : Type} [Fintype I] [AddCommGroup B] (degree : I → ℤ) (Y : I → B) :
    W.genusPoint degree Y = ∑ i, kroneckerSym D (degree i) • Y i := by
  unfold ShellData.TorsionShell.genusPoint
  simp_rw [genus_reciprocity hD hs W.r index hr]

/-- The genus character at its natural modulus. -/
noncomputable def genusChar (hD : D ≡ 1 [ZMOD 4]) : DirichletCharacter ℂ D.natAbs :=
  kroneckerChar ℂ D (.inr hD) (by rintro rfl; revert hD; decide)

theorem genusChar_apply (hD : D ≡ 1 [ZMOD 4]) (h : ℤ) :
    genusChar hD h = (kroneckerSym D h : ℂ) :=
  kroneckerChar_intCast _ _ _

theorem genusChar_isQuadratic (hD : D ≡ 1 [ZMOD 4]) : (genusChar hD).IsQuadratic :=
  kroneckerChar_isQuadratic _ _

theorem genusChar_neg_one (hD : D ≡ 1 [ZMOD 4]) : genusChar hD (-1) = (D.sign : ℂ) :=
  kroneckerChar_neg_one _ _

theorem genusChar_prod (hD : D ≡ 1 [ZMOD 4]) (hs : Squarefree D.natAbs)
    (r : J → ℕ) [∀ j, Fact (r j).Prime] (index : J ≃ ↥D.natAbs.primeFactors)
    (hr : ∀ j, r j = (index j).val) (h : ℤ) :
    genusChar hD h = ∏ j, (legendreSym (r j) h : ℂ) := by
  rw [genusChar_apply, ← genus_reciprocity hD hs r index hr, Int.cast_prod]

variable {P : ℕ}

/-- Extension to a common level by pulling back on units. -/
noncomputable def genusCharAt (hD : D ≡ 1 [ZMOD 4]) (hP : D.natAbs ∣ P) :
    DirichletCharacter ℂ P :=
  DirichletCharacter.changeLevel hP (genusChar hD)

theorem genusCharAt_apply (hD : D ≡ 1 [ZMOD 4]) (hP : D.natAbs ∣ P)
    {h : ℤ} (hc : IsCoprime h P) : genusCharAt hD hP h = (kroneckerSym D h : ℂ) := by
  rw [genusCharAt, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hP hc, genusChar_apply]

theorem genusCharAt_prod (hD : D ≡ 1 [ZMOD 4]) (hP : D.natAbs ∣ P)
    (hs : Squarefree D.natAbs) (r : J → ℕ) [∀ j, Fact (r j).Prime]
    (index : J ≃ ↥D.natAbs.primeFactors) (hr : ∀ j, r j = (index j).val)
    {h : ℤ} (hc : IsCoprime h P) :
    genusCharAt hD hP h = ∏ j, (legendreSym (r j) h : ℂ) := by
  rw [genusCharAt_apply hD hP hc, ← genus_reciprocity hD hs r index hr, Int.cast_prod]

/-- Multiplying the genus sign with an orientation weight gives the
product character on the common level. Both weights may vanish off the
permitted support. -/
theorem genus_scalar (hD : D ≡ 1 [ZMOD 4]) (hP : D.natAbs ∣ P)
    (hs : Squarefree D.natAbs) (r : J → ℕ) [∀ j, Fact (r j).Prime]
    (index : J ≃ ↥D.natAbs.primeFactors) (hr : ∀ j, r j = (index j).val)
    (ψ : DirichletCharacter ℂ P) {X : Type*} [SMul ℤ X] (ω : X → ℤ) (w : X → ℂ)
    {h : ℤ} (hc : IsCoprime h P) (x : X)
    (hω : ω (h • x) = (∏ j, legendreSym (r j) h) * ω x)
    (hw : w (h • x) = ψ h * w x) :
    (ω (h • x) : ℂ) * w (h • x) =
      (genusCharAt hD hP * ψ) h * ((ω x : ℂ) * w x) := by
  rw [hω, genus_reciprocity hD hs r index hr, Int.cast_mul, hw,
    MulChar.mul_apply, genusCharAt_apply hD hP hc, mul_mul_mul_comm]

#print axioms genus_reciprocity
#print axioms ShellData.TorsionShell.genusPoint_eq_kronecker
#print axioms genusChar
#print axioms genusChar_apply
#print axioms genusChar_isQuadratic
#print axioms genusChar_neg_one
#print axioms genusChar_prod
#print axioms genusCharAt
#print axioms genusCharAt_apply
#print axioms genusCharAt_prod
#print axioms genus_scalar

end PrimeTwists
