import ECValueLift
import ECCharts
import ECCompose
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange

/-!
# Algebraic values of a parametrization

The complex chart cover pulls back along the fixed embedding of the algebraic
closure of the rationals. A single nonvanishing chart gives an algebraic
value. Every other nonvanishing chart represents this same value, so the
construction commutes with Galois actions and is independent of the chart.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize.Parameter
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n : ℕ} (F : Parameter B n)

private theorem map_order {L : Type} [Field L] [DecidableEq L] (f : Tate.K →+* L)
    {W : WeierstrassCurve Tate.K} {T : W.toAffine.Point} (h : addOrderOf T = n) :
    addOrderOf (T.mapAlong f f.injective) = n := by
  let m : W.toAffine.Point →+ (W.map f).toAffine.Point :=
    AddMonoidHom.mk' (Point.mapAlong f f.injective) (Point.mapAlong_add f f.injective)
  exact (addOrderOf_injective m (Point.mapAlong_injective f f.injective) T).trans h

theorem coversQbar : Covers F.charts n Tate.K := by
  intro W _ T h
  obtain ⟨c,hc,he⟩ := F.covers _ _ (map_order Tate.embedding h)
  refine ⟨c, hc, (map_nonzero Tate.embedding _).mp ?_⟩
  rwa [map_triple, map_tuple]

private theorem complex_chart (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (T : W.toAffine.Point) (h : addOrderOf T = n) {c : Chart} (hc : c ∈ F.charts)
    (he : atTriple c (tuple W T) ≠ 0) :
    Represents (F.value (W.map Tate.embedding) (T.mapAlong Tate.embedding Tate.embedding.injective))
      (Tate.embedding ∘ atTriple c (tuple W T)) := by
  have hn := (map_nonzero Tate.embedding _).mpr he
  rw [map_triple, map_tuple] at hn ⊢
  exact F.regular _ _ (map_order Tate.embedding h) c hc hn

private theorem lift_value (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (T : W.toAffine.Point) (h : addOrderOf T = n) :
    ∃ Q, embed B Q =
      F.value (W.map Tate.embedding) (T.mapAlong Tate.embedding Tate.embedding.injective) := by
  obtain ⟨c,hc,he⟩ := F.coversQbar W T h
  exact embed_value _ _ (F.complex_chart W T h hc he)

/-- Extend the algebraic value by zero away from points of exact order n. -/
def overQbar (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point) :
    Tate.Points B.model :=
  if h : addOrderOf T = n then (F.lift_value W T h).choose else 0

theorem overQbar_embed (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    (h : addOrderOf T = n) :
    embed B (F.overQbar W T) =
      F.value (W.map Tate.embedding) (T.mapAlong Tate.embedding Tate.embedding.injective) := by
  rw [overQbar, dite_eq_left h]
  exact (F.lift_value W T h).choose_spec

theorem overQbar_spec (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    (h : addOrderOf T = n) : Shows F.charts W T (F.overQbar W T) := by
  intro c hc he
  apply (embed_iff (B := B) _ _).mp
  rw [F.overQbar_embed W T h]
  exact F.complex_chart W T h hc he

theorem overQbar_galois (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    (h : addOrderOf T = n) (g : GQ) :
    F.overQbar (W.map g.toAlgHom.toRingHom)
        (T.mapAlong g.toAlgHom.toRingHom g.toAlgHom.toRingHom.injective) =
      Tate.act B.model g (F.overQbar W T) := by
  have ht := map_order g.toAlgHom.toRingHom h
  apply Shows.unique F.coversQbar ht (F.overQbar_spec _ _ ht)
  intro c hc he
  rw [← map_tuple, ← map_triple] at he ⊢
  exact (conjugate_iff (B := B) g _ _).mpr
    (F.overQbar_spec W T h c hc ((map_nonzero g.toAlgHom.toRingHom _).mp he))

theorem overQbar_generator (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    (h : addOrderOf T = n) (k : ℕ) (hk : k.Coprime n) :
    F.overQbar W (k • T) = F.overQbar W T := by
  have hk' : (addOrderOf T).Coprime k := by rwa [h, Nat.coprime_comm]
  have ht : addOrderOf (k • T) = n := hk'.addOrderOf_nsmul.trans h
  apply embed_injective B
  rw [F.overQbar_embed _ _ ht, F.overQbar_embed _ _ h, ← Nat.cast_smul_eq_nsmul ℤ,
    Point.mapAlong_zsmul, natCast_zsmul]
  exact F.generator _ _ (map_order Tate.embedding h) k hk

theorem overQbar_iso (V W : WeierstrassCurve Tate.K) [V.IsElliptic] [W.IsElliptic]
    (e : Isogeny V.toAffine W.toAffine) (he : e.degree = 1) (T : V.toAffine.Point)
    (h : addOrderOf T = n) :
    F.overQbar W ((Hom.ofIsogeny e).pointMap T) = F.overQbar V T := by
  have ht := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) T h
  apply embed_injective B
  rw [F.overQbar_embed _ _ ht, F.overQbar_embed _ _ h, ← Hom.pointMap_map, Hom.ofIsogeny_map]
  exact F.iso _ _ (e.map Tate.embedding) ((e.degree_map _).trans he) _ (map_order Tate.embedding h)

#print axioms coversQbar
#print axioms overQbar_embed
#print axioms overQbar_spec
#print axioms overQbar_galois
#print axioms overQbar_generator
#print axioms overQbar_iso

end PrimeTwists.Elliptic.Specialize.Parameter
