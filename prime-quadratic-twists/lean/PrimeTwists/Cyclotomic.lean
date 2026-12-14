module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import PrimeTwists.Frobenius
public import PrimeTwists.Residues
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius

@[expose] public section

/-!
# Cyclotomic realization of units, unit signatures and the 2-adic character

Restrict to the finite cyclotomic field inside the chosen algebraic closure.
The exponent of the action on roots of unity gives a unit, whose class modulo
squares recovers the local signature at every prime away from the modulus.
Comparison on all 2-power roots of unity then identifies the 2-adic value.
-/

namespace PrimeTwists

open scoped NumberField

private theorem exists_cyclotomic_layer (Q : ℕ) [NeZero Q] :
    ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
      IsCyclotomicExtension {Q} ℚ F := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) Q
  let E := IntermediateField.adjoin ℚ {ζ}
  let : IsCyclotomicExtension {Q} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {Q} ℚ E
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {Q} ℚ E
  exact ⟨⟨E⟩, ‹IsCyclotomicExtension {Q} ℚ E›⟩

/-- The full exponent of the action on roots of unity, before taking any
quotient. Every subset of the finite target has open preimage. -/
theorem cyclotomic_units_of_frobenius (Q : ℕ) (hQ : 0 < Q) (fr : ℕ → GQ)
    (hfr : ∀ p : ℕ, p.Prime → ∀ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
      ∃ P : Ideal (𝓞 F), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        IsArithFrobAt ℤ ((fr p).restrictNormal F) P) :
    ∃ u : GQ →* (ZMod Q)ˣ, (∀ S : Set (ZMod Q)ˣ, IsOpen (u ⁻¹' S)) ∧
      ∀ p : ℕ, p.Prime → ∀ h : p.Coprime Q, u (fr p) = ZMod.unitOfCoprime p h := by
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨F, hF⟩ := exists_cyclotomic_layer Q
  let : NumberField F := ⟨⟩
  let r : GQ →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  let c := (IsCyclotomicExtension.Rat.galEquivZMod Q F).toMonoidHom
  refine ⟨c.comp r, ?_, ?_⟩
  · intro S
    have hr : Continuous r := InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField
    exact (isOpen_discrete (c ⁻¹' S)).preimage hr
  · intro p hp h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP, hL, hfrP⟩ := hfr p hp F
    exact (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime
      h P ((fr p).restrictNormal F)).mp hfrP

/-- Any choice of absolute arithmetic Frobenius lifts realizes the same
unit signatures at primes coprime to the positive modulus. -/
theorem cyclotomic_signature_of_frobenius (Q : ℕ) (hQ : 0 < Q) (fr : ℕ → GQ)
    (hfr : ∀ p : ℕ, p.Prime → ∀ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
      ∃ P : Ideal (𝓞 F), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        IsArithFrobAt ℤ ((fr p).restrictNormal F) P) :
    ∃ χ : GQ →* UnitSignatures Q, (∀ s, IsOpen {g | χ g = s}) ∧
      ∀ p : ℕ, p.Prime → p.Coprime Q → χ (fr p) = residueSig Q p := by
  obtain ⟨u, hu, huf⟩ := cyclotomic_units_of_frobenius Q hQ fr hfr
  let π := QuotientGroup.mk' (squareUnits Q)
  refine ⟨π.comp u, fun s => hu {x | π x = s}, ?_⟩
  intro p hp h
  rw [MonoidHom.comp_apply, huf p hp h, residueSig, dite_eq_left h]

/-- Cyclotomic signature for the simultaneous Frobenius lifts over ℚ. -/
theorem cyclotomic_signature (Q : ℕ) (hQ : 0 < Q) :
    ∃ χ : GQ →* UnitSignatures Q, (∀ s, IsOpen {g | χ g = s}) ∧
      ∀ p : ℕ, p.Prime → p.Coprime Q → χ (frob p) = residueSig Q p :=
  cyclotomic_signature_of_frobenius Q hQ frob frob_spec

/-- The integral 2-adic cyclotomic character of the absolute Galois group. -/
noncomputable def cyclotomicTwo : GQ →* ℤ_[2] :=
  (Units.coeHom _).comp <|
    (cyclotomicCharacter (AlgebraicClosure ℚ) 2).comp
      (MulSemiringAction.toRingAut GQ (AlgebraicClosure ℚ))

theorem continuous_cyclotomicTwo : Continuous cyclotomicTwo :=
  Units.continuous_val.comp <| cyclotomicCharacter.continuous 2 ℚ (AlgebraicClosure ℚ)

/-- At each odd prime the simultaneous lift acts by the prime itself on
all 2-power roots of unity, hence has this exact 2-adic value. -/
theorem cyclotomicTwo_frob (p : ℕ) (hp : p.Prime) (h : p.Coprime 2) :
    cyclotomicTwo (frob p) = p := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hF⟩ := exists_cyclotomic_layer (2 ^ n)
  let : NumberField F := ⟨⟩
  obtain ⟨P, hP, hL, hfrP⟩ := frob_spec p hp F
  have hfinite := (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime
    (h.pow_right n) P ((frob p).restrictNormal F)).mp hfrP
  let u := Units.map (PadicInt.toZModPow n : ℤ_[2] →+* ZMod (2 ^ n)).toMonoidHom
    (cyclotomicCharacter (AlgebraicClosure ℚ) 2 (frob p).toRingEquiv)
  have hu : IsCyclotomicExtension.Rat.galEquivZMod (2 ^ n) F ((frob p).restrictNormal F) = u :=
    AlgEquiv.galEquivZMod_restrictNormal (frob p) u fun z hz =>
      cyclotomicCharacter.spec 2 (n := n) (frob p).toRingEquiv z hz
  rw [map_natCast]
  exact congrArg Units.val (hu.symm.trans hfinite)

#print axioms cyclotomic_units_of_frobenius
#print axioms cyclotomic_signature_of_frobenius
#print axioms cyclotomic_signature
#print axioms continuous_cyclotomicTwo
#print axioms cyclotomicTwo_frob

end PrimeTwists
