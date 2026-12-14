import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local

/-!
# Sizes of local cohomology groups of elliptic torsion

Local duality and the Weil pairing identify the orders of second and zeroth
cohomology. Away from the residue characteristic the local Euler factor is one.
-/

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open IsDedekindDomain NumberField

namespace PrimeTwists.Descent

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The Weil pairing identifies the Tate dual of the torsion with the torsion itself. -/
theorem local_h2_card (E : WeierstrassCurve F) [E.IsElliptic] (m : ℕ) (hm : IsUnit (m : F)) :
    Nat.card (H2 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) =
      Nat.card (H0 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) := by
  have := hm.neZero_natCast
  rw [natCard_H2_eq_natCard_H0_internalHom hm (E.TorsionCoeff m)
    (fun P ↦ AddSubgroup.torsionBy.nsmul P)]
  exact Nat.card_congr (Equiv.ofBijective _
    (explicitCoeff0_bijective _ _ (E.torsionCoeffWeilDual_bijective m hm))).symm

/-- The local Euler characteristic with the residue-characteristic contribution retained. -/
theorem local_h1_card_mixed (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]
    (E : WeierstrassCurve F) [E.IsElliptic] (m : ℕ) (hm : m ≠ 0) :
    Nat.card (H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) =
      Nat.card (H0 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) ^ 2 *
        p ^ (Module.finrank ℚ_[p] F * padicValNat p (m ^ 2)) := by
  have := FinitePadicExtension.charZero F p
  have hu : IsUnit (m : F) := (Nat.cast_ne_zero.mpr hm).isUnit
  have := hu.neZero_natCast
  rw [natCard_H1_eq_mul p F (E.TorsionCoeff m), local_h2_card E m hu,
    E.natCard_torsionCoeff hu, ← sq]

/-- For a finite extension of ℚ_p and p ∤ m, the order of H¹(F,E[m])
is the square of the order of the Galois invariants in E[m]. -/
theorem local_h1_card (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]
    (E : WeierstrassCurve F) [E.IsElliptic] (m : ℕ) (hp : ¬ p ∣ m) :
    Nat.card (H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) =
      Nat.card (H0 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) ^ 2 := by
  have hm : m ≠ 0 := fun h ↦ hp (h ▸ dvd_zero p)
  have hpm : ¬ p ∣ m ^ 2 := fun h ↦ hp ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  rw [local_h1_card_mixed p E m hm, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpm,
    mul_zero, pow_zero, mul_one]

/-- The finite-place version for ℚ, using the prime corresponding to the place.
The inverse of the canonical equivalence supplies the compatible p-adic algebra. -/
theorem adic_h1_card (v : HeightOneSpectrum (𝓞 ℚ))
    (E : WeierstrassCurve (v.adicCompletion ℚ)) [E.IsElliptic] (m : ℕ)
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ m) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ)) (E.TorsionCoeff m)) =
      Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion ℚ)) (E.TorsionCoeff m)) ^ 2 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact p.1.Prime := ⟨p.2⟩
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
  let _ : Algebra ℚ_[p.1] (v.adicCompletion ℚ) := e.toRingHom.toAlgebra
  have : Module.Finite ℚ_[p.1] (v.adicCompletion ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ_[p.1] (v.adicCompletion ℚ)) e.surjective
  have : ValuativeExtension ℚ_[p.1] (v.adicCompletion ℚ) :=
    ValuativeExtension.of_continuous_algebraMap e.continuous
  exact local_h1_card p.1 E m hp

/-- Finiteness in the same setting follows from the positive cardinal of the invariants. -/
theorem adic_h1_finite (v : HeightOneSpectrum (𝓞 ℚ))
    (E : WeierstrassCurve (v.adicCompletion ℚ)) [E.IsElliptic] (m : ℕ)
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ m) :
    Finite (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ)) (E.TorsionCoeff m)) := by
  have : NeZero m := ⟨fun h ↦ hp (h ▸ dvd_zero _)⟩
  apply Nat.finite_of_card_ne_zero
  rw [adic_h1_card v E m hp]
  exact pow_ne_zero _ Nat.card_pos.ne'

#print axioms local_h2_card
#print axioms local_h1_card_mixed
#print axioms local_h1_card
#print axioms adic_h1_card
#print axioms adic_h1_finite

end PrimeTwists.Descent
