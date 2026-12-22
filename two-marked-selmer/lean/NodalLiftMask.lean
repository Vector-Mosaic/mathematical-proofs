import Mask
import NodalLiftSmooth

/-! # Local factor of an orbit in the finite sieve

The common dilation is four. Smoothness excludes the prime two,
so the multiplicity uses the discriminant of the original label. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit Glue SingularFlags Mask

variable {q P p : ℕ} {x : Label} {o : IntegralOrbit}

theorem orbitMult_mask (hp : p.Prime) (hn : D o.out ≠ 0)
    (ho : o ∈ raw q P x) (he : ¬ exceptional o p) :
    orbitMult o p = 1 + (model x).Δ.natAbs.factorization p / 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hlabel := (show Passes q P x (rationalize o.out) from ho).label
  have hd := int_disc hlabel
  have hs : delta ((Int.castRingHom (ZMod p)).mapMatrix o.out) = 0 →
      Smooth ((Int.castRingHom (ZMod p)).mapMatrix o.out) :=
    fun hz => by_contra fun h => he ⟨hz,h⟩
  have hM : p ≠ 2 → ¬ p ∣ (4:ℤ).natAbs := by
    intro heq hb
    exact heq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ (2:ℕ)^2 from hb)))
  have h := orbitMult_scaled p o.out hd hn hM hs
  rwa [integralOrbit_out] at h

/-- In the support the nonzero discriminant follows from membership
in its set of prime factors. This is the nodal clause of the window. -/
theorem orbitMult_supported (ho : o ∈ raw q P x) (hp : p ∈ orbitSupport o)
    (he : ¬ exceptional o p) :
    orbitMult o p = 1 + (model x).Δ.natAbs.factorization p / 2 := by
  obtain ⟨hpr,_,hn⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  exact orbitMult_mask hpr (Int.natAbs_ne_zero.mp hn) ho he

end TwoMarked.NodalLift

#print axioms TwoMarked.NodalLift.orbitMult_supported

