import ECIdealData

/-!
# The level character on a point

It suffices to prescribe the action of the integral generator.
At a split level, the two roots differ by a unit even at powers of two.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

/-- The CM generator satisfies X² − X + c = 0 in every action. -/
theorem quadratic_action {R : Type} [Ring R] (a : 𝓞 F.K →+* R) :
    a F.theta * a F.theta = a F.theta - (F.c : R) := by
  have ht := (QuadraticAlgebra.lift.symm F.order.symm.toAlgHom).property
  change F.theta * F.theta = (-F.c) • (1 : 𝓞 F.K) + (1 : ℤ) • F.theta at ht
  rw [one_smul, zsmul_eq_mul, mul_one, Int.cast_neg, add_comm, ← sub_eq_add_neg] at ht
  rw [← map_mul, ht, map_sub, map_intCast]

theorem level_unit [NeZero n] (hs : SplitField n F) (q : 𝓞 F.K →ₐ[ℤ] ZMod n) :
    IsUnit (2 * q F.theta - 1) := by
  have hd : (NumberField.discr F.K).natAbs.Coprime n := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpn
    let : Fact p.Prime := ⟨hp⟩
    have he := hs.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpn,NeZero.ne n⟩) hp
    have hz : legendreSym p (NumberField.discr F.K) = 0 := (legendreSym.eq_zero_iff p _).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpd))
    rw [hz, legendreSym.at_one] at he
    contradiction
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hd
  have hneg : NumberField.discr F.K < 0 := hs.1.trans (by decide)
  have he : (((NumberField.discr F.K).natAbs : ℕ) : ZMod n) =
      -((NumberField.discr F.K : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hneg, Int.cast_neg]
  rw [he] at hu
  have hu' : IsUnit ((NumberField.discr F.K : ℤ) : ZMod n) := by simpa only [neg_neg] using hu.neg
  have ed : 1 - 4*F.c = NumberField.discr F.K := by
    have h := hs.2.1.eq
    unfold Domain.c
    omega
  have hr := congrArg q F.theta_relation
  rw [ed, map_pow, map_sub, map_mul, map_one, map_ofNat, map_intCast] at hr
  exact isUnit_of_mul_isUnit_left (by rw [← sq, hr]; exact hu' : IsUnit ((2*q F.theta - 1)*(2*q F.theta - 1)))

/-- A point on which the generator acts by the specified scalar. -/
theorem line_of_theta (a : 𝓞 F.K →+* Endo W) (q : 𝓞 F.K →ₐ[ℤ] ZMod n)
    {T : W.toAffine.Point} (ht : addOrderOf T = n)
    (m : ℤ) (hm : q F.theta = m) (he : (a F.theta).pointMap T = m • T) :
    Line (F := F) a q T := by
  have h : ∀ z, a z ∈ level T := by
    intro z
    obtain ⟨x,rfl⟩ := F.order.symm.surjective z
    rw [← x.re_smul_add_im_smul, map_add, map_zsmul, map_zsmul, map_one, map_add,
      map_zsmul, map_zsmul, map_one]
    exact (level T).add_mem ((level T).zsmul_mem (level T).one_mem _)
      ((level T).zsmul_mem ((level_mem T _).mpr ⟨m,he⟩) _)
  let b := a.codRestrict (level T) h
  have hh : (scalar T ht).comp b = q.toRingHom :=
    theta_ext F _ _ (((scalar_eq_iff T ht (b F.theta) m).mpr he).trans hm.symm)
  intro z k hk
  exact (scalar_eq_iff T ht (b z) k).mp ((DFunLike.congr_fun hh z).trans hk)

#print axioms level_unit
#print axioms line_of_theta
end PrimeTwists.Elliptic
