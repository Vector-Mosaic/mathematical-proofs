import KDNumber
import KDMove
import KDThetaTransport
import KDGoodGal
import KDTransport
import KDLinear

/-!
# A single open subgroup for numbering the principal CM lines

The CM action, good models and all transports between conjugates are
fixed before choosing the inert prime. At primes larger than the common
degree bound these transports induce linear equivalences of torsion.
The action of the CM generator then gives the required cyclic numbering
and the determinant detects odd rotations.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny Filter
open scoped Classical NumberField WeierstrassCurve Topology

variable {F : Domain} {n : ℕ} {τ : F.K →ₐ[ℚ] Tate.K}
    (D : Family Tate.K F (cmType τ))

/-- The line numbering and all four properties of its rotation character
follow from the intertwiners and the trivial inertia action away from p. -/
private theorem numbered_of_linear (hs : SplitField n F)
    (κ : QuadraticAction (NumberField.discr F.K)) (H : Subgroup GQ) [H.Normal]
    (hW : ∀ u : H, (D.W 1).map u.val.toRingHom = D.W 1)
    {p : ℕ} [Fact p.Prime] (hinert : legendreSym p (NumberField.discr F.K) = -1)
    (hi : ∀ (r : ℕ) [Fact r.Prime], r ≠ p → ∀ u : H, Inr r u → galTorsion (hW u) p = 1)
    (hcomm : ∀ u v, galTorsionHom H hW p u (cmTheta D p v) =
      cmTheta D p (galTorsionHom H hW p u v))
    (hconj : ∀ g : GQ, ∃ e : Tor (D.W 1) p ≃ₗ[ZMod p] Tor (D.W 1) p,
      (∀ u v, e (galTorsionHom H hW p (Wheel.conjBy H g u) v) =
        galTorsionHom H hW p u (e v)) ∧
      (κ.χ g = 1 → ∀ v, e (cmTheta D p v) = cmTheta D p (e v)) ∧
      (κ.χ g = -1 → ∀ v, e (cmTheta D p v) = e v - cmTheta D p (e v))) :
    ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H κ.χ p δ ∧ Numbered (D.W 1) δ := by
  obtain ⟨w,δ,hl,hw,hzero,hodd,hδ⟩ := exists_galois_wheel (cmTheta D p) (F.c : ZMod p)
    (cmTheta_finrank D p) (cmTheta_nonsquare hs hinert) (cmTheta_relation D p)
    H κ.χ (galTorsionHom H hW p) (galTorsionHom_locallyConstant H hW p) hcomm hconj
  refine ⟨δ, ⟨hl,hδ,?_,?_⟩, w, ?_⟩
  · intro r hr hrp u hu
    exact hzero u (hi r hrp u hu)
  · intro u a ha ha'
    exact hodd u (det_galTorsion_nonsquare (hW u) ha ha')
  · intro u _ i
    exact Subtype.ext (hw u i)

/-- Choose the subgroup and the bound simultaneously. Any further condition A
holding near the identity can be imposed on the entire subgroup. -/
theorem principal_numbered (hs : SplitField n F)
    (hreal : Tate.conjugation Tate.embedding (D.W 1).j = (D.W 1).j)
    (κ : QuadraticAction (NumberField.discr F.K)) (A : GQ → Prop) (ha : ∀ᶠ g in 𝓝 1, A g) :
    ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
      (∀ u : H, A u) ∧ (∀ u : H, κ.χ u = 1) ∧
      ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime], legendreSym p (NumberField.discr F.K) = -1 →
        ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H κ.χ p δ ∧ Numbered (D.W 1) δ := by
  obtain ⟨N,e,hd,hm⟩ := move_isogenies (D.W 1) (family_conjugate_to_principal D hs hreal)
  have hκ : ∀ᶠ g : GQ in 𝓝 1, κ.χ g = 1 :=
    ((isOpen_discrete ({1} : Set ℤˣ)).preimage κ.continuous).mem_nhds (x := 1) (map_one _)
  have hgood := near_good_gal (D.W 1) (fun r _ => bounded_j D hs (TateReduction.valuation r) 1)
  obtain ⟨H,hn,ho,h⟩ := exists_normal_near_one
    ((ha.and hκ).and ((near_fix_curve (D.W 1)).and
      ((near_one_hom (D.action 1 F.theta)).and (hgood.and hm))))
  have hW (u : H) : (D.W 1).map u.val.toRingHom = D.W 1 := (h u).2.1
  have hθ (u : H) := (h u).2.2.1 (hW u) (hW u)
  have hinr (u : H) := (h u).2.2.2.1 (hW u)
  have hmove (u : H) (g : GQ) := (h u).2.2.2.2 g (hW u) (hW (Wheel.conjBy H g u))
  refine ⟨H,hn,ho,fun u => (h u).1.1,fun u => (h u).1.2,N,?_⟩
  intro p hp hprime hinert
  refine numbered_of_linear D hs κ H hW hinert ?_ ?_ ?_
  · intro r hr hrp u hu
    exact hinr u p r hrp hu
  · intro u v
    apply Subtype.ext
    rw [galTorsionHom_apply, galTorsion_eq_galPoint, cmTheta_apply, cmTheta_apply,
      galTorsion_eq_galPoint]
    exact hθ u v.val
  intro g
  have hdeg : (e g).degree.Coprime p := (hprime.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (e g).degree_ne_zero)
      ((hd g).trans_lt hp))).symm
  refine ⟨conjugateLinear (D.W 1) g (e g) hdeg, ?_, ?_, ?_⟩
  · intro u v
    apply Subtype.ext
    rw [conjugateLinear_apply, galTorsionHom_apply, galTorsion_eq_galPoint,
      galTorsionHom_apply, galTorsion_eq_galPoint, conjugateLinear_apply]
    exact hmove u g v.val
  · intro hg v
    apply Subtype.ext
    rw [conjugateLinear_apply, cmTheta_apply, cmTheta_apply, conjugateLinear_apply]
    exact (cmTheta_transport D hs κ g (e g) v.val).1 hg
  · intro hg v
    apply Subtype.ext
    rw [conjugateLinear_apply, cmTheta_apply, AddSubgroup.coe_sub, cmTheta_apply,
      conjugateLinear_apply]
    exact (cmTheta_transport D hs κ g (e g) v.val).2 hg

#print axioms principal_numbered

end PrimeTwists.Descent
