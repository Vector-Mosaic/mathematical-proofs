import ECDescent
import ECSSAction
import ECFree
import ECLinear

/-!
# The lifting correspondence from connectivity and the CM family

Start from a separable isogeny from a CM reduction. Projection to the
prescribed character on the tangent line gives a separable CM-linear
isogeny. A minimal one from the entire class group is an isomorphism.
Freeness identifies its ideal class uniquely.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny TauCeti.Multiquadratic
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

variable {ρ : 𝓞 F.K →+* K} {D : Family K F ρ}

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem Family.deuring (D : Family K F ρ) (hp : 3 < p)
    (hs : SplitField n F) (hi : legendreSym p (NumberField.discr F.K) = -1)
    (conn : ConnectedSS K p) : Deuring D := by
  have hΔ := hs.2.1
  have hc : 0 < F.c := by have := hs.1; unfold Domain.c; omega
  have he : 1 - 4*F.c = NumberField.discr F.K := by
    have := hΔ.eq
    unfold Domain.c
    omega
  have hd : Squarefree (1 - 4*F.c) := by
    rw [he]
    have hm := hΔ.eq
    exact ((Int.isFundamentalDiscr_iff_squarefree.mp (isFundamentalDiscr_discr F.dim)).resolve_right
      (by omega)).2
  refine ⟨fun i => inert_noncomm (D.action i) hp hΔ hi conn, ?_⟩
  intro V ev ss a ha
  have hss : V.IsSupersingular p := inert_ss a hΔ hi
  have hδ : tangent (D.W 1) (D.action 1 (2*F.theta-1)) ≠ 0 := by
    have hn : (NumberField.discr F.K : ZMod p) ≠ 0 := fun h0 =>
      (show (-1 : ℤ) ≠ 0 by decide) (hi.symm.trans ((legendreSym.eq_zero_iff p _).mpr h0))
    have hu := congrArg ((tangent (D.W 1)).comp (D.action 1)) F.theta_relation
    rw [he,map_intCast,map_pow,RingHom.comp_apply] at hu
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hu
    let _ := ZMod.algebra K p
    exact hn ((algebraMap (ZMod p) K).injective (by rw [map_intCast,map_zero,hu]))
  let reachable (m : ℕ) := ∃ (i : F.Pic) (φ : Isogeny (D.W i).toAffine V.toAffine),
      Sep φ ∧ Intertwines (F := F) (D.action i) a φ ∧ φ.degree = m
  have hex : ∃ m, reachable m := by
    obtain ⟨u,hu⟩ := conn _ _ (inert_ss (D.action 1) hΔ hi) hss
    obtain ⟨e,hes,hei⟩ := linear_isogeny (F := F) (D.action 1) a ((D.type 1).trans ha.symm)
      hδ u hu
    exact ⟨e.degree,1,e,hes,hei,rfl⟩
  obtain ⟨i,e,hes,hei,hed⟩ := Nat.find_spec hex
  have ho : e.degree = 1 := by
    by_contra hne
    obtain ⟨j,d,hds,hdi,hlt⟩ := D.smaller hc hd i (inert_ss (D.action i) hΔ hi) a e hes hei hne
    exact Nat.find_min hex (hlt.trans_eq hed) ⟨j,d,hds,hdi,rfl⟩
  refine ⟨i, ⟨e.dual,e.degree_dual.trans ho,hei.inverse ho⟩, ?_⟩
  rintro j ⟨d,hd,hdi⟩
  exact (class_free D hc (d.comp e) (by rw [degree_comp,hd,ho,one_mul]) (hei.trans hdi)).symm

#print axioms Family.deuring
end PrimeTwists.Elliptic
