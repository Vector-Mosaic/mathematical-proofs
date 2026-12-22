import SingularFlagsUnique
import WitnessSoluble
import NodalLiftMask

/-! # Local solubility away from the singular discriminant locus

A unit discriminant gives a smooth point directly. At a smooth zero of
the discriminant the singular flag puts the double root at infinity.
The residual quadratic is separable, so the second lifting argument
applies and its point pulls back through the first binary change. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit Glue QuarticGap SingularFlags

theorem soluble_node {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p) (B : Mat ℤ_[p])
    (hs : Smooth (PadicInt.toZMod.mapMatrix B)) :
    LocalLift.Soluble (asPadic B) := by
  obtain ⟨g,hg,hc,hpair,hh,ht⟩ := exists_flag hs
  obtain ⟨u,_,_,_,hq,_⟩ := normal_form B g hg hc hpair hh ht
  have hi := integral_quarticOf (asPadic_integral (u • B)) 0
  specialize hq 0
  let v := G'.map (algebraMap ℤ_[p] ℚ_[p]) u
  have htr : Transforms (v.val 0) (firstQuartic (asPadic B))
      (firstQuartic (asPadic (u • B))) := by
    rw [asPadic, asPadic, G'.map_smul]
    exact transforms_firstQuartic v.val _ v.property
  exact Witness.Soluble.nodal_tensor hp (v.isUnit_det 0).ne_zero htr hi
    hq.a (hq.b.trans_lt hq.bad) hq.c hq.simple

private theorem soluble_good {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {B : Mat ℚ_[p]} (hi : LocalLift.integral B) (hd : ‖disc (quarticOf B 0)‖ = 1) :
    LocalLift.Soluble B := by
  have eq : quarticOf B 0 = firstQuartic B := rfl
  have h := integral_quarticOf hi 0
  rw [eq] at h hd
  exact Witness.Soluble.good_tensor hp h hd

theorem soluble {o : IntegralOrbit} {p : Nat.Primes} (hp : 17 ≤ p.val)
    (he : ¬ Mask.exceptional o p.val) :
    LocalLift.Soluble (atPlace (rationalize o.out) p) := by
  by_cases hd : p.val ∣ (D o.out).natAbs
  · have hz := (delta_mod p.val o.out).mpr hd
    have hs : Smooth ((Int.castRingHom (ZMod p.val)).mapMatrix o.out) :=
      by_contra fun h => he ⟨hz,h⟩
    rw [int_atPlace, ← completion_eq]
    apply soluble_node hp
    rwa [completion_reduce]
  · apply soluble_good hp (integral_atPlace o.out p)
    rw [disc_atPlace, norm_int_iff]
    exact p.property.coprime_iff_not_dvd.mpr hd

end TwoMarked.NodalLift

#print axioms TwoMarked.NodalLift.soluble

