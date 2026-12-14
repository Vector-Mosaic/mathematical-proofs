import HCompare
import KDNumber
import KDNeighbor
import KDFrobCM
import KDTransport

/-!
# The trace relation on a parametrization

The Hecke identity holds up to translation on the characteristic-zero curve. Its
right-hand side uses the actual cardinality of the rational special fibre.
The point on the left is a sum over individual cyclic quotients, each with
the image of the given marking. The auxiliary numbering does not matter.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny Filter
open scoped Classical NumberField WeierstrassCurve Topology

variable {B : ShortCurve} {n p : ℕ} {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K}

/-- Before weighting, the sum can be translated by a common point. -/
def TranslatedRow {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    {H : Subgroup GQ} (δ : H →* Multiplicative (ZMod (p+1)))
    (R X : Tate.Points B.model) : Prop :=
  ∃ β : ZMod (p+1) → Tate.Points B.model,
    (∀ (h : H) i, Tate.act B.model h (β i) = β ((δ h).toAdd + i)) ∧
    (∑ i, β i) = fibreTrace s • X + R ∧
    ∀ (g : GQ) i, s.red (Tate.act B.model g (β i)) =
      s.F (s.red (Tate.act B.model g X))

theorem translated_sub [Fact p.Prime] {s : Fibre B p} {H : Subgroup GQ}
    {δ : H →* Multiplicative (ZMod (p+1))} {R X Y : Tate.Points B.model}
    (a : TranslatedRow s δ R X) (b : TranslatedRow s δ R Y) :
    Row s δ (X - Y) := by
  obtain ⟨α,ha,sa,ra⟩ := a
  obtain ⟨β,hb,sb,rb⟩ := b
  refine ⟨fun k => α k - β k,?_,?_,?_⟩
  · intro h k
    rw [map_sub,ha,hb]
  · rw [Finset.sum_sub_distrib,sa,sb,add_sub_add_right_eq_sub,zsmul_sub]
  · intro g k
    rw [map_sub,map_sub,ra,rb,map_sub,map_sub,map_sub]

/-- There is one neighbourhood of the identity on which every member
of a fixed marked family and every chosen transport is defined. -/
def Stabilizes (D : Family Tate.K F (cmType τ))
    (T : ∀ i, (D.W i).toAffine.Point)
    (e : ∀ i, Isogeny (D.W 1).toAffine (D.W i).toAffine)
    (g : GQ) : Prop :=
  ∀ i, (D.W i).map g.toRingHom = D.W i ∧
    (∀ h, galPoint (g := g) h (T i) = T i) ∧
    ∀ h k X, galPoint (g := g) k ((e i).toPointHom X) =
      (e i).toPointHom (galPoint (g := g) h X)

theorem near_stabilizes (D : Family Tate.K F (cmType τ))
    (T : ∀ i, (D.W i).toAffine.Point)
    (e : ∀ i, Isogeny (D.W 1).toAffine (D.W i).toAffine) :
    ∀ᶠ g in 𝓝 (1 : GQ), Stabilizes D T e g := by
  unfold Stabilizes
  exact eventually_all.mpr fun i => (near_fix_curve (D.W i)).and
    ((near_fix_point (T i)).and (near_one_isogeny (e i)))

theorem row_of_numbered (P : Parameter B n) [Fact p.Prime] (s : Fibre B p)
    (h3 : 3 < p) (hc : p.Coprime n) (D : Family Tate.K F (cmType τ))
    (hs : SplitField n F) (hi : legendreSym p (NumberField.discr F.K) = -1)
    (i : F.Pic) (T : (D.W i).toAffine.Point) (ht : addOrderOf T = n)
    (v : Values n s) (hv : ∀ (M : Good s) (X : M.up), addOrderOf X = n →
      v.atPair M.bar (M.red X) = s.red (P.overQbar M.W X))
    {H : Subgroup GQ} (hW : ∀ u : H, (D.W i).map u.val.toRingHom = D.W i)
    (hT : ∀ u : H, galPoint (hW u) T = T)
    {δ : H →* Multiplicative (ZMod (p+1))} (hw : Numbered (D.W i) δ)
    {R : Tate.Points B.model} (htr : ∀ w : ZMod (p+1) ≃ Lines (D.W i) p,
      (∑ k, neighbor P (D.W i) T (w k)) = fibreTrace s • P.overQbar (D.W i) T + R)
    : TranslatedRow s δ R (P.overQbar (D.W i) T) := by
  obtain ⟨w, hw⟩ := hw
  refine ⟨fun k => neighbor P (D.W i) T (w k), ?_, htr w, ?_⟩
  · intro u k
    rw [act_neighbor P _ _ _ ht hc (hW u) (hT u), hw u]
  · intro g k
    exact red_act_neighbor_all P _ _ _ ht hc g v hv (cm_inert_model s h3 D hs hi i g)

#print axioms near_stabilizes
#print axioms row_of_numbered
end PrimeTwists.Descent
