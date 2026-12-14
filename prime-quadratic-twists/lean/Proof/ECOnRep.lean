import ECCompose
import ECConjugate

/-!
# Oriented actions on representatives of supersingular pairs

An isomorphism of pairs may change the chosen generator of the cyclic
subgroup. The transported action has the same scalar on every multiple
of the image generator, hence on the representative's generator.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

theorem on_representative {K : Type} [Field K] [IsAlgClosed K] {F : Domain}
    {n : ℕ} [NeZero n] (P : Pair K n) (a : 𝓞 F.K →+* Endo P.W)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (hl : Line (F := F) a q P.T) :
    ∃ (i : Index K n) (b : 𝓞 F.K →+* (representative i).R),
      (representative i).differential.comp b = (tangent P.W).comp a ∧
      ((representative i).onLevel.comp b).toIntAlgHom = q ∧
      ∃ e : Isogeny P.W.toAffine (representative i).W.toAffine, e.degree = 1 ∧
        Intertwines (F := F) a ((level (representative i).T).subtype.comp b) e := by
  let i : Index K n := Quotient.mk (pairSetoid K n) P
  let Q := representative i
  have heq : P.Equivalent Q := Quotient.exact (Quotient.out_eq i).symm
  obtain ⟨e, he, hk⟩ := heq
  obtain ⟨c, hi, hd⟩ := move_action (F := F) a e he
  have hgen : Q.T ∈ AddSubgroup.zmultiples ((Hom.ofIsogeny e).pointMap P.T) := by
    rw [Pair.Equivalent.generated (A := P) (B := Q) e he hk]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp hgen
  have hq : Line (F := F) c q Q.T := by
    intro z k h
    rw [← hr, Hom.pointMap_zsmul, hi.maps hl z k h, smul_comm]
  have lift (z : 𝓞 F.K) : q z = (((q z).val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmem (z : 𝓞 F.K) : c z ∈ level Q.T :=
    (level_mem Q.T _).mpr ⟨_, hq z _ (lift z)⟩
  let b : 𝓞 F.K →+* Q.R := c.codRestrict (level Q.T) hmem
  refine ⟨i, b, hd, ?_, e, he, hi⟩
  ext z
  exact ((Q.subgroup (b z) _).mpr (hq z _ (lift z))).trans (lift z).symm

#print axioms on_representative

end PrimeTwists.Elliptic
