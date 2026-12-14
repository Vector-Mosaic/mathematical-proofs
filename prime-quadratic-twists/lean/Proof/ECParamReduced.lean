import ECParamAlgebraic
import ECParamModel
import ECGoodLiftMap
import ECParamPower

/-!
# Reduction of a parametrization on marked elliptic curves

Lift each pair of exact order n, evaluate in characteristic zero, and reduce.
The integral chart identities give existence. A surviving chart forces
agreement for all lifts. Isomorphisms lift with their action on markings,
and Frobenius acts directly on the chart identities in the special fibre.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize.Parameter
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ} [NeZero n] [Fact p.Prime]
    (F : Parameter B n) (s : Fibre B p) (hc : p.Coprime n)

omit [Fact p.Prime] in
private theorem marked_away {A : Type} [AddCommGroup A] {T : A} (ht : addOrderOf T = n)
    (hn : p.Coprime n) : Away p T :=
  ⟨n, hn, ((addOrderOf_eq_iff (NeZero.pos n)).mp ht).1⟩

include hc in
private theorem exists_reduced (W : WeierstrassCurve s.field) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = n) :
    ∃ Y : s.points, Shows F.charts W T Y := by
  obtain ⟨M,U,he,hu,ht'⟩ := lift_marked s hc W T ht
  cases he
  have hr : M.red U = T := ht'
  rw [← hr]
  exact ⟨_, shows_reduce M U (marked_away hu hc) _ (F.overQbar_spec M.W U hu)⟩

private def reducedValue (W : WeierstrassCurve s.field) [W.IsElliptic]
    (T : W.toAffine.Point) : s.points :=
  if ht : addOrderOf T = n then (F.exists_reduced s hc W T ht).choose else 0

private theorem reduced_spec (W : WeierstrassCurve s.field) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = n) :
    Shows F.charts W T (F.reducedValue s hc W T) := by
  rw [reducedValue, dite_eq_left ht]
  exact (F.exists_reduced s hc W T ht).choose_spec

private theorem reduced_zero (W : WeierstrassCurve s.field) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T ≠ n) :
    F.reducedValue s hc W T = 0 := by
  rw [reducedValue, dite_eq_right ht]

variable (h : Covers F.charts n s.field)
include h

/-- Every good lift computes the same value, by uniqueness on a surviving chart. -/
private theorem reduced_agrees (M : Good s) (T : M.up) (ht : addOrderOf T = n) :
    F.reducedValue s hc M.bar (M.red T) = s.red (F.overQbar M.W T) := by
  have ha := marked_away ht hc
  have hr : addOrderOf (M.red T) = n := (reduce_order s (W := M.W) ha).trans ht
  exact Shows.unique h hr (F.reduced_spec s hc _ _ hr)
    (shows_reduce M T ha _ (F.overQbar_spec M.W T ht))

private theorem reduced_generator (W : WeierstrassCurve s.field) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = n) (k : ℕ) (hk : k.Coprime n) :
    F.reducedValue s hc W (k • T) = F.reducedValue s hc W T := by
  obtain ⟨M,U,he,hu,ht'⟩ := lift_marked s hc W T ht
  cases he
  have hr : M.red U = T := ht'
  have hk' : (addOrderOf U).Coprime k := by rwa [hu, Nat.coprime_comm]
  have hkU : addOrderOf (k • U) = n := hk'.addOrderOf_nsmul.trans hu
  rw [← hr, ← map_nsmul, F.reduced_agrees s hc h M _ hkU,
    F.reduced_agrees s hc h M U hu, F.overQbar_generator M.W U hu k hk]

private theorem reduced_iso (V W : WeierstrassCurve s.field) [V.IsElliptic] [W.IsElliptic]
    (e : Isogeny V.toAffine W.toAffine) (he : e.degree = 1) (T : V.toAffine.Point) :
    F.reducedValue s hc W ((Hom.ofIsogeny e).pointMap T) = F.reducedValue s hc V T := by
  by_cases ht : addOrderOf T = n
  · obtain ⟨M,U,hM,hu,ht'⟩ := lift_marked s hc V T ht
    cases hM
    have hr : M.red U = T := ht'
    obtain ⟨N,ψ,hN,hψ,hmap⟩ := lift_iso M W e he
    cases hN
    have hm : N.red ((Hom.ofIsogeny ψ).pointMap U) =
        (Hom.ofIsogeny e).pointMap (M.red U) := hmap U (marked_away hu hc)
    have hn := preserved_order ψ (by rw [hψ]; exact Nat.coprime_one_left n) U hu
    rw [← hr, ← hm, F.reduced_agrees s hc h N _ hn, F.reduced_agrees s hc h M U hu,
      F.overQbar_iso M.W N.W ψ hψ U hu]
  · have ho := preserved_order e (by rw [he]; exact Nat.coprime_one_left (addOrderOf T)) T rfl
    rw [F.reduced_zero s hc _ _ (ho.trans_ne ht), F.reduced_zero s hc V T ht]

private theorem reduced_power (W : WeierstrassCurve s.field) [W.IsElliptic]
    (T : W.toAffine.Point) :
    s.F (F.reducedValue s hc W T) = F.reducedValue s hc (W.map (frobenius s.field p))
      ((Hom.ofIsogeny (relativeFrobeniusIsogeny p W.toAffine)).pointMap T) := by
  have ho := order_power s W T
  by_cases ht : addOrderOf T = n
  · exact Shows.unique h (ho.trans ht)
      (shows_power s W T _ (F.reduced_spec s hc W T ht))
      (F.reduced_spec s hc _ _ (ho.trans ht))
  · rw [F.reduced_zero s hc W T ht, map_zero, F.reduced_zero s hc _ _ (ho.trans_ne ht)]

include hc in
/-- Reduction preserves the parametrization on every marked good model.
The resulting values are invariant under change of cyclic generator and
isomorphism and are equivariant for arithmetic Frobenius. -/
theorem make_values :
    ∃ v : Values n s, ∀ (M : Good s) (T : M.up), addOrderOf T = n →
      v.atPair M.bar (M.red T) = s.red (F.overQbar M.W T) := by
  refine ⟨{ atPair := F.reducedValue s hc
            generator := F.reduced_generator s hc h
            iso := F.reduced_iso s hc h
            power := F.reduced_power s hc h }, ?_⟩
  exact F.reduced_agrees s hc h

#print axioms make_values

end PrimeTwists.Elliptic.Specialize.Parameter
