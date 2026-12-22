import TransferenceLocal
import GlueOpposite
import GlueExceptional
import MaskCubic

/-! # The change of integral representative at a smooth discriminant zero -/

namespace TwoMarked.Moving

open Orbit Glue SingularFlags

theorem smooth_change {p : ℕ} [Fact p.Prime] (B : Mat ℤ)
    (hs : Smooth ((Int.castRingHom (ZMod p)).mapMatrix B))
    (hd : (p:ℤ)^2 ∣ D B) :
    ∃ C, changeAt p B C := by
  have hp : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨u,hu,hi⟩ := NodalLift.smooth_move B hp hs hd
  obtain ⟨C,_,hc⟩ := lift_opposite ⟨p,Fact.out⟩ B u hu hp hi
  exact ⟨C,hc C rfl⟩

/-- The second orbit can be chosen before choosing its representative.
This lets the independent archimedean reduction at that endpoint act
without any new loss in the determinant. -/
theorem opposite {o : IntegralOrbit} {p : ℕ} {A : Mat ℤ} (hp : p.Prime)
    (h : integralOrbit A = o) (hd : (p:ℤ)^2 ∣ D A) (he : ¬Mask.exceptional o p) :
    ∃ o' : IntegralOrbit, forget o' = forget o ∧
      ∀ B' : Mat ℤ, integralOrbit B' = o' →
        ∃ g : Fin 4 → Orbit.Small ℤ, (∀ i, |(g i).det| = p) ∧ transform g A = (p:ℤ)^2 • B' := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : delta ((Int.castRingHom (ZMod p)).mapMatrix A) = 0 := by
    rw [← map_delta]
    obtain ⟨k,hk⟩ := hd
    change delta A = _ at hk
    rw [hk,map_mul,map_pow,map_natCast,ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have hs : Smooth ((Int.castRingHom (ZMod p)).mapMatrix A) :=
    by_contra fun hh => he ((Mask.exceptional_iff h p).mpr ⟨hz,hh⟩)
  obtain ⟨B,hB⟩ := smooth_change A hs hd
  refine ⟨integralOrbit B,(hB.rational hp.ne_zero).trans (congrArg forget h),?_⟩
  intro B' hB'
  obtain ⟨g,hg,_,ht⟩ := hB.replace hB'
  exact ⟨g,hg,ht⟩

end TwoMarked.Moving

#print axioms TwoMarked.Moving.opposite
