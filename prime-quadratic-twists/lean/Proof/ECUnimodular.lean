import ECLineAction
import ECLine
import ECGenerator
import ECChar

/-!
# The cyclic subgroup for a split quotient

If the chosen root is m, the image of θ − (1 − m) on the n-torsion
has determinant zero and unit trace. It generates the required line.
All uses of the determinant here are at the full integer n.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

def onTor (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) :
    Endo W →+* Module.End (ZMod n) (Tor W n) where
  toFun z := z.torsionLinearMap n
  map_one' := by rw [Hom.one_def, Hom.torsionLinearMap_id]; rfl
  map_zero' := Hom.torsionLinearMap_zero n
  map_add' _ _ := Hom.torsionLinearMap_add _ _ n
  map_mul' _ _ := by rw [Hom.mul_def, Hom.torsionLinearMap_comp]; rfl

variable [NeZero n] [IsAlgClosed K]

/-- The characteristic polynomial on the full n-torsion. -/
theorem det_shift (a : 𝓞 F.K →+* Endo W) (hs : SplitField n F) (hn : (n : K) ≠ 0)
    (m : ℤ) : LinearMap.det (onTor W n (a F.theta) - (m : Module.End (ZMod n) (Tor W n))) =
      (m : ZMod n)^2 - m + (F.c : ZMod n) := by
  have hc : 0 < F.c := by
    have h := hs.1
    unfold Domain.c
    omega
  have hd := quadratic_degree hc _ (quadratic_action (F := F) a) m
  rw [← map_intCast (onTor W n), ← map_sub]
  change LinearMap.det (Hom.torsionLinearMap _ _) = _
  rw [Hom.det_torsionLinearMap hn, ← Int.cast_natCast, hd]
  push_cast
  rfl

theorem tor_line (a : 𝓞 F.K →+* Endo W) (hs : SplitField n F) (hn : (n : K) ≠ 0)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (m : ℤ) (hm : q F.theta = (m : ZMod n)) :
    ∃ T : Tor W n, addOrderOf T = n ∧ onTor W n (a F.theta) T = m • T ∧
      ∀ U : Tor W n, onTor W n (a F.theta) U = m • U → ∃ k : ℤ, U = k • T := by
  let R := Module.End (ZMod n) (Tor W n)
  let z := onTor W n (a F.theta)
  let f := z - ((1-m : ℤ) : R)
  have hm' : (m : ZMod n) * m = (m : ZMod n) - (F.c : ZMod n) := by
    rw [← hm]
    exact quadratic_action (F := F) q.toRingHom
  have hd : LinearMap.det f = 0 := by
    rw [show f = onTor W n (a F.theta) - ((1-m : ℤ) : R) from rfl,
      det_shift a hs hn]
    push_cast
    linear_combination hm'
  have hu : IsUnit (LinearMap.det (f - 1) - 1) := by
    have h := level_unit hs q
    rw [hm] at h
    have he : f - 1 = onTor W n (a F.theta) - ((2 - m : ℤ) : R) := by
      dsimp only [f,z,R]
      rw [sub_sub, show (2-m:ℤ) = (1-m)+1 by ring, Int.cast_add, Int.cast_one]
    rw [he, det_shift a hs hn]
    push_cast
    convert h.neg using 1
    linear_combination hm'
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy W.toAffine n hn
  obtain ⟨X,hX,hG⟩ := rank_two_line b f hd hu cyclic_image
  refine ⟨f X,hX,?_,?_⟩
  · have hz : z * z = z - (F.c : R) := by
      rw [show z = onTor W n (a F.theta) from rfl, ← map_mul, quadratic_action (F := F),
        map_sub, map_intCast]
    have eq : (z - (m : R)) * f = 0 := by
      have hc : ((m : R) * m) = (m : R) - (F.c : R) := by
        simpa only [map_mul, map_intCast, map_sub] using
          congrArg (algebraMap (ZMod n) (Module.End (ZMod n) (Tor W n))) hm'
      dsimp only [f,R] at *
      push_cast
      noncomm_ring [hz, hc, Int.cast_commute m z |>.eq]
    have h := DFunLike.congr_fun eq X
    change (z - (m : R)) (f X) = 0 at h
    dsimp only [R] at h
    rw [LinearMap.sub_apply, intCast_apply_eq_smul] at h
    exact sub_eq_zero.mp h
  · intro U hU
    obtain ⟨k,hk⟩ := hG U
    have h' : (2*m-1) • U = k • f X := by
      rw [← hk]
      dsimp only [f,z,R]
      rw [LinearMap.sub_apply, hU, intCast_apply_eq_smul, ← sub_smul]
      congr 1
      ring
    obtain ⟨u,hu⟩ := level_unit hs q
    obtain ⟨k',hk'⟩ := ZMod.ringHom_surjective (Int.castRingHom (ZMod n)) (u⁻¹ : (ZMod n)ˣ)
    change (k' : ZMod n) = _ at hk'
    have hprod : ((k' * (2*m-1) : ℤ) : ZMod n) = 1 := by
      push_cast
      rw [hk', ← hm, ← hu, Units.inv_mul]
    refine ⟨k' * k, ?_⟩
    rw [mul_smul, ← h', ← mul_smul, ← Int.cast_smul_eq_zsmul (R := ZMod n), hprod, one_smul]

theorem unique_line (a : 𝓞 F.K →+* Endo W) (hs : SplitField n F) (hn : (n : K) ≠ 0)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) :
    ∃ T : W.toAffine.Point, addOrderOf T = n ∧ Line (F := F) a q T ∧
      ∀ U : W.toAffine.Point, addOrderOf U = n → Line (F := F) a q U → ∃ k : ℤ, U = k • T := by
  let m : ℤ := (q F.theta).val
  have hm : q F.theta = (m : ZMod n) := by rw [show m = _ from rfl, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  obtain ⟨T, ht, hθ, he⟩ := tor_line a hs hn q m hm
  have ht' : addOrderOf T.val = n :=
    (addOrderOf_injective (Tor W n).subtype Subtype.val_injective T).trans ht
  refine ⟨T.val, ht', line_of_theta a q ht' m hm (congrArg Subtype.val hθ), ?_⟩
  intro U hU hu
  have htor : U ∈ Tor W n := by
    change (n : ℤ) • U = 0
    rw [← hU, natCast_zsmul, addOrderOf_nsmul_eq_zero]
  obtain ⟨k,hk⟩ := he ⟨U,htor⟩ (Subtype.ext (hu F.theta m hm))
  exact ⟨k, congrArg Subtype.val hk⟩

/-- Equal quotient characters imply equal subgroups. -/
theorem line_multiples (a : 𝓞 F.K →+* Endo W) (hs : SplitField n F) (hn : (n : K) ≠ 0)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (U V : W.toAffine.Point)
    (hu : addOrderOf U = n) (hv : addOrderOf V = n)
    (lu : Line (F := F) a q U) (lv : Line (F := F) a q V) : ∃ k : ℤ, U = k • V := by
  obtain ⟨T,ht,_,hle⟩ := unique_line a hs hn q
  have hc : Nat.card (AddSubgroup.zmultiples T) = n := (Nat.card_zmultiples _).trans ht
  have : Finite (AddSubgroup.zmultiples T) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact NeZero.ne n)
  have heq : AddSubgroup.zmultiples V = AddSubgroup.zmultiples T := by
    apply AddSubgroup.eq_of_le_of_card_ge
    · obtain ⟨k,hk⟩ := hle V hv lv
      exact AddSubgroup.zmultiples_le.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hk.symm⟩)
    rw [hc,Nat.card_zmultiples,hv]
  obtain ⟨m,hm⟩ := hle U hu lu
  have ho : U ∈ AddSubgroup.zmultiples V := by
    rw [heq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m,hm.symm⟩
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ho
  exact ⟨k,hk.symm⟩

#print axioms tor_line
#print axioms unique_line
#print axioms line_multiples
end PrimeTwists.Elliptic
