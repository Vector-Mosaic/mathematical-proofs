module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Frobenius

@[expose] public section

/-!
# Simultaneous arithmetic Frobenius lifts over the rationals

At ramified primes the Frobenius congruence can hold for several lifts.
Intersect the closed sets of possible lifts in the absolute Galois group.
The compositum of two finite Galois fields gives a smaller such set.
-/

namespace PrimeTwists

open scoped NumberField
open Ideal

/-- The absolute Galois group with its Krull topology. -/
abbrev GQ := Gal(AlgebraicClosure ℚ/ℚ)

abbrev Level := FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)

def liftsAt (p : ℕ) (F : Level) : Set GQ :=
  {σ | ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
    IsArithFrobAt ℤ (σ.restrictNormal F) Q}

private theorem liftsAt_closed (p : ℕ) (F : Level) : IsClosed (liftsAt p F) := by
  let S : Set Gal(F/ℚ) :=
    {τ | ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      IsArithFrobAt ℤ τ Q}
  exact (isClosed_discrete S).preimage
    (InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField)

private theorem liftsAt_nonempty (p : ℕ) (hp : p.Prime) (F : Level) :
    (liftsAt p F).Nonempty := by
  let : NumberField F := ⟨⟩
  have hpi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := (Ideal.span_singleton_prime hpi.ne_zero).mpr hpi
  obtain ⟨Q, hQ, hQP⟩ := (Ideal.nonempty_primesOver (S := 𝓞 F) P).some
  have hp0 : P ≠ ⊥ := by simpa [P, Ideal.span_singleton_eq_bot] using hp.ne_zero
  let : Finite (𝓞 F ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q)
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(F/ℚ) Q
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ
  exact ⟨σ, Q, hQ, hQP, hτ⟩

private theorem contract_frob {K L : Type} [Field K] [Field L] [Algebra ℚ K]
    [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L] [Normal ℚ K]
    {σ : Gal(L/ℚ)} {Q : Ideal (𝓞 L)} (hσ : IsArithFrobAt ℤ σ Q) :
    IsArithFrobAt ℤ (σ.restrictNormal K) (Q.under (𝓞 K)) := by
  intro x
  have hmap : algebraMap (𝓞 K) (𝓞 L) (σ.restrictNormal K • x) =
      σ • algebraMap (𝓞 K) (𝓞 L) x := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap K L (σ.restrictNormal K (x : K)) = σ (algebraMap K L (x : K))
    exact AlgEquiv.restrictNormal_commutes σ K x
  rw [Ideal.mem_under, MulSemiringAction.toAlgHom_apply, map_sub, hmap, map_pow,
    Ideal.under_under]
  exact hσ (algebraMap (𝓞 K) (𝓞 L) x)

private theorem liftsAt_antitone (p : ℕ) : Antitone (liftsAt p) := by
  intro E F hEF σ hσ
  let : Algebra E F := RingHom.toAlgebra (Subsemiring.inclusion hEF)
  let : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let : IsScalarTower E F (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  obtain ⟨Q, hQ, hQP, hτ⟩ := hσ
  refine ⟨Q.under (𝓞 E), Ideal.IsPrime.under _ Q, ?_, ?_⟩
  · rw [Ideal.liesOver_iff, Ideal.under_under]
    exact hQP.over
  · have hr : σ.restrictNormal E = (σ.restrictNormal F).restrictNormal E :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E F σ
    rw [hr]
    exact contract_frob hτ

theorem all_lifts_nonempty (p : ℕ) (hp : p.Prime) :
    (⋂ F, liftsAt p F).Nonempty :=
  IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (liftsAt p)
    (liftsAt_antitone p).directed_ge (liftsAt_nonempty p hp)
    (fun F => (liftsAt_closed p F).isCompact) (liftsAt_closed p)

/-- A single absolute lift for each prime. At nonprime indices use the identity. -/
noncomputable def frob (p : ℕ) : GQ :=
  if hp : p.Prime then (all_lifts_nonempty p hp).choose else 1

/-- Restriction to every finite Galois intermediate field is an arithmetic
Frobenius at some prime above p. This includes ramified primes. -/
theorem frob_spec (p : ℕ) (hp : p.Prime)
    (F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) :
    ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      IsArithFrobAt ℤ ((frob p).restrictNormal F) Q := by
  rw [frob, dite_eq_left hp]
  exact Set.mem_iInter.mp (all_lifts_nonempty p hp).choose_spec F

#print axioms frob
#print axioms frob_spec

end PrimeTwists
