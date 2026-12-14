import Mathlib
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-! Jacobi twists, their primitive representatives and omitted Euler factors. -/

noncomputable section

namespace PrimeTwists.Moment

open DirichletCharacter

variable {M n : ℕ}

private def localQuadratic (n : ℕ) (p : n.primeFactors) : DirichletCharacter ℂ n :=
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  changeLevel (Nat.dvd_of_mem_primeFactors p.property)
    ((quadraticChar (ZMod p.val)).ringHomComp (Int.castRingHom ℂ))

/-- The character attached to the squarefree radical of the modulus. -/
def jacobiCharacter (n : ℕ) : DirichletCharacter ℂ n :=
  ∏ p : n.primeFactors, localQuadratic n p

/-- Product at the full modulus, extended by zero on its nonunits. -/
def twistCharacter (ψ : DirichletCharacter ℂ M) (n : ℕ) : DirichletCharacter ℂ (M*n) :=
  changeLevel (dvd_mul_right M n) ψ * changeLevel (dvd_mul_left n M) (jacobiCharacter n)

/-- Replace the first character by its primitive representative before forming the product. -/
def primitiveTwist (ψ : DirichletCharacter ℂ M) (n : ℕ) :
    DirichletCharacter ℂ (ψ.conductor*n) :=
  twistCharacter ψ.primitiveCharacter n

theorem jacobiCharacter_apply (hs : Squarefree n) (k : ℕ) :
    jacobiCharacter n k = (jacobiSym (k : ℤ) n : ℂ) := by
  let : NeZero n := ⟨hs.ne_zero⟩
  by_cases hk : k.Coprime n
  · have hp (p : n.primeFactors) : localQuadratic n p k = (jacobiSym (k:ℤ) p.val : ℂ) := by
      let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      unfold localQuadratic
      rw [changeLevel_natCast_of_coprime _ _ hk, MulChar.ringHomComp_apply,
        ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]
      rfl
    let ev : DirichletCharacter ℂ n →* ℂ :=
      ⟨⟨fun χ => χ k, MulChar.one_apply ((ZMod.isUnit_iff_coprime k n).mpr hk)⟩,
        fun _ _ => rfl⟩
    change ev (∏ p : n.primeFactors, localQuadratic n p) = _
    rw [map_prod]
    change ∏ p : n.primeFactors, localQuadratic n p k = _
    have h : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
      fun _ h => (Nat.prime_of_mem_primeFactorsList h).ne_zero
    simp_rw [hp]
    rw [← Int.cast_prod, Finset.prod_coe_sort n.primeFactors (fun m => jacobiSym (k:ℤ) m), ← Nat.toFinset_factors,
      List.prod_toFinset _ hs.nodup_primeFactorsList, ← jacobiSym.list_prod_right h,
      Nat.prod_primeFactorsList hs.ne_zero]
  · have hn : jacobiSym (k:ℤ) n = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      exact hk
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime k n).mp hk), hn, Int.cast_zero]

theorem jacobiCharacter_isPrimitive [NeZero n] (ho : Odd n) (hs : Squarefree n) :
    (jacobiCharacter n).IsPrimitive := by
  have hcond (p : n.primeFactors) : (localQuadratic n p).conductor = p.val := by
    let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    unfold localQuadratic
    apply conductor_changeLevel_quadraticChar
    · simp
    · exact fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors p.property)
  rw [isPrimitive_def, jacobiCharacter, conductor_prod_of_pairwise_coprime _ (.inr (NeZero.ne n))]
  · simp_rw [hcond]
    rw [Finset.prod_coe_sort n.primeFactors (fun m => m)]
    exact Nat.prod_primeFactors_of_squarefree hs
  · intro i _ j _ hij
    rw [hcond, hcond, Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)]
    exact mt Subtype.ext hij

variable (ψ : DirichletCharacter ℂ M)

private theorem nonunit_apply {k : ℕ} (h : ¬ k.Coprime M) : ψ k = 0 :=
  MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime k M).mp h)

theorem twistCharacter_apply (hs : Squarefree n) (k : ℕ) :
    twistCharacter ψ n k = ψ k * (jacobiSym (k : ℤ) n : ℂ) := by
  rw [← jacobiCharacter_apply hs]
  by_cases h : k.Coprime (M*n)
  · rw [twistCharacter, MulChar.mul_apply, changeLevel_natCast_of_coprime _ _ h,
      changeLevel_natCast_of_coprime _ _ h]
  · rw [nonunit_apply _ h]
    exact ((mul_eq_zero.mpr ((not_and_or.mp (mt Nat.coprime_mul_iff_right.mpr h)).imp
      (nonunit_apply ψ) (nonunit_apply _)))).symm

theorem primitiveTwist_apply (hs : Squarefree n) (k : ℕ) :
    primitiveTwist ψ n k = ψ.primitiveCharacter k * (jacobiSym (k : ℤ) n : ℂ) :=
  twistCharacter_apply _ hs k

theorem primitiveTwist_dvd (n : ℕ) : ψ.conductor * n ∣ M * n :=
  mul_dvd_mul_right ψ.conductor_dvd_level n

theorem primitiveTwist_changeLevel (n : ℕ) :
    changeLevel (primitiveTwist_dvd ψ n) (primitiveTwist ψ n) = twistCharacter ψ n := by
  unfold primitiveTwist twistCharacter
  rw [map_mul, ← changeLevel_trans, ← changeLevel_trans]
  congr 1
  exact ((changeLevel_trans _ ψ.conductor_dvd_level (dvd_mul_right M n)).trans <|
    congrArg (changeLevel (dvd_mul_right M n)) ψ.changeLevel_primitiveCharacter)

theorem twistCharacter_agrees {k : ℕ} (hk : k.Coprime (M*n)) :
    twistCharacter ψ n k = primitiveTwist ψ n k := by
  rw [← primitiveTwist_changeLevel, changeLevel_natCast_of_coprime _ _ hk]

variable [NeZero M] [NeZero n]

theorem twistCharacter_conductor (ho : Odd n) (hs : Squarefree n) (hc : M.Coprime n) :
    (twistCharacter ψ n).conductor = ψ.conductor * n := by
  have hp := (isPrimitive_def _).mp (jacobiCharacter_isPrimitive ho hs)
  rw [twistCharacter, conductor_mul_of_coprime, conductor_changeLevel, conductor_changeLevel, hp]
  rw [conductor_changeLevel, conductor_changeLevel, hp]
  exact hc.of_dvd_left ψ.conductor_dvd_level

theorem primitiveTwist_isPrimitive (ho : Odd n) (hs : Squarefree n) (hc : M.Coprime n) :
    (primitiveTwist ψ n).IsPrimitive := by
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  rw [isPrimitive_def, primitiveTwist,
    twistCharacter_conductor _ ho hs (hc.of_dvd_left ψ.conductor_dvd_level),
    (isPrimitive_def _).mp ψ.primitiveCharacter_isPrimitive]

theorem twistCharacter_eq_one_iff (ho : Odd n) (hs : Squarefree n) (hc : M.Coprime n) :
    twistCharacter ψ n = 1 ↔ n = 1 ∧ ψ = 1 := by
  rw [eq_one_iff_conductor_eq_one, twistCharacter_conductor _ ho hs hc,
    mul_eq_one, eq_one_iff_conductor_eq_one, and_comm]

theorem primitiveTwist_eq_one_iff (ho : Odd n) (hs : Squarefree n) (hc : M.Coprime n) :
    primitiveTwist ψ n = 1 ↔ n = 1 ∧ ψ = 1 := by
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  rw [eq_one_iff_conductor_eq_one, (isPrimitive_def _).mp (primitiveTwist_isPrimitive ψ ho hs hc),
    mul_eq_one, eq_one_iff_conductor_eq_one, and_comm]

omit [NeZero M] [NeZero n] in
theorem primitiveTwist_inv_apply (hs : Squarefree n) (k : ℕ) :
    (primitiveTwist ψ n)⁻¹ k = ψ.primitiveCharacter⁻¹ k * (jacobiSym (k : ℤ) n : ℂ) := by
  let : NeZero n := ⟨hs.ne_zero⟩
  rw [MulChar.inv_apply_eq_inv', primitiveTwist_apply ψ hs, mul_inv,
    MulChar.inv_apply_eq_inv']
  by_cases hk : (k : ℤ).gcd n = 1
  · rcases jacobiSym.eq_one_or_neg_one hk with h|h <;> simp [h]
  · simp [jacobiSym.eq_zero_iff_not_coprime.mpr hk]

/-- The factors indexed by primes dividing the Jacobi modulus already equal one
for the primitive twist. Thus the entire correction is indexed by primes of M,
even when some of these divide the conductor of ψ. -/
theorem twistCharacter_LFunction [NeZero ψ.conductor] {w : ℂ} (hw : w ≠ 1) :
    LFunction (twistCharacter ψ n) w = LFunction (primitiveTwist ψ n) w *
      ∏ p ∈ M.primeFactors, (1 - primitiveTwist ψ n p * (p : ℂ)^(-w)) := by
  rw [← primitiveTwist_changeLevel, LFunction_changeLevel _ _ (.inr hw),
    Nat.primeFactors_mul (NeZero.ne M) (NeZero.ne n)]
  congr 1
  symm
  apply Finset.prod_subset Finset.subset_union_left
  intro p hp hm
  have hh := (Finset.mem_union.mp hp).resolve_left hm
  have hnp : ¬ p.Coprime (ψ.conductor*n) :=
    mt (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hh)).mp
      (not_not.mpr (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hh) _))
  rw [nonunit_apply _ hnp, zero_mul, sub_zero]

omit [NeZero M] in
/-- Dirichlet series of the dual primitive twist on the far side of its functional equation. -/
theorem primitiveTwist_dual_LSeries [NeZero ψ.conductor] (hs : Squarefree n)
    {s : ℂ} (hs' : 1 < (1-s).re) :
    LFunction (primitiveTwist ψ n)⁻¹ (1-s) =
      LSeries (fun k => ψ.primitiveCharacter⁻¹ k * (jacobiSym (k : ℤ) n : ℂ)) (1-s) := by
  rw [LFunction_eq_LSeries _ hs']
  simp_rw [primitiveTwist_inv_apply ψ hs]

end PrimeTwists.Moment
