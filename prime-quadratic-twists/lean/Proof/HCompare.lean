import HUVelu
import HULift
import HUParam
import HUExist
import HAvoid
import HConstancy
import HBad
import HFinite
import HDifference

/-!
# Comparing Hecke differences over the two fields

An injective sequence of algebraic abscissas can be sent to any
transcendental number. Lifting the whole marked list at once then
contradicts finiteness of the special image. For descent back to
algebraic points we evaluate constant lists.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic Elliptic.Specialize Filter TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p n : ℕ} [Fact p.Prime] (P : Parameter B n)

theorem rel_total (hc : p.Coprime n) (a : ℤ)
    {L : Eval} {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}
    [∀ i, (W i).IsElliptic] [V.IsElliptic]
    {T : ∀ i, (W i).toAffine.Point} {U : V.toAffine.Point}
    (h : L.Rel T U) (ht : ∀ i, addOrderOf (T i) = n) (hu : addOrderOf U = n)
    {v : ∀ i, Fin (p+1) → (W i).toAffine.Point} {u : Fin (p+1) → V.toAffine.Point}
    (r : ∀ j, L.Rel (fun i => v i j) (u j))
    (hv : ∀ i, Directions p (v i)) (hd : Directions p u) :
    L.Rel (W := fun _ => B.model⁄Tate.K) (V := B.model⁄ℂ)
      (fun i => total P p a (W i) (T i) (v i) (hv i)) (ctotal P p a V U u hd) := by
  have hr (j : Fin (p+1)) := Eval.rel_projection (r j) (fun i => (hv i).1 j) (hd.1 j) h
  have ho (j : Fin (p+1)) (i : ℕ) :
      addOrderOf ((projection (W i) (v i j) ((hv i).1 j)).toPointHom (T i)) = n := by
    have he := preserved_order (projection (W i) (v i j) ((hv i).1 j))
      (by rw [projection_degree]; exact hc) _ (ht i)
    rwa [Hom.pointMap_ofIsogeny_eq_toPointHom] at he
  have hv' (j : Fin (p+1)) :
      addOrderOf ((projection V (u j) (hd.1 j)).toPointHom U) = n := by
    have he := preserved_order (projection V (u j) (hd.1 j))
      (by rw [projection_degree]; exact hc) _ hu
    rwa [Hom.pointMap_ofIsogeny_eq_toPointHom] at he
  have hs (j : Fin (p+1)) := rel_value P (hr j) (ho j) (hv' j)
  exact (Eval.Rel.sum_univ L (L.curve_base B) hs).sub ((rel_value P h ht hu).zsmul a)

theorem ctotal_algebraic (hn : n ≠ 0) (hc : p.Coprime n) (a : ℤ)
    (s : Fibre B p)
    (hf : Set.Finite {Q : s.points | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic)
      (T : W.toAffine.Point) (_ : addOrderOf T = n) (u : Fin (p+1) → W.toAffine.Point)
      (hu : Directions p u), s.red (total P p a W T u hu) = Q})
    (V : WeierstrassCurve ℂ) [V.IsElliptic] (U : V.toAffine.Point) (hu : addOrderOf U = n)
    (u : Fin (p+1) → V.toAffine.Point) (hd : Directions p u) :
    IsAlgebraic ℚ (ctotal P p a V U u hd).xCoord := by
  by_contra h
  obtain ⟨x,hx,avoid⟩ := avoiding s _ hf
  obtain ⟨L,hL⟩ := ultra_eval x hx _ h
  obtain ⟨W,hW,T,v,-,ht,ho,r,hv⟩ := L.lift_list hn V U hu u hd
  have he := (rel_total P hc a ht ho hu r hv hd).2.2.1.trans hL.symm
  obtain ⟨i,hi⟩ := ((L.eq _ _).mp he).exists
  exact avoid i _ ⟨W i,hW i,T i,ho i,v i,hv i,rfl⟩ hi

theorem total_constant (hn : n ≠ 0) (hc : p.Coprime n) (a : ℤ)
    (s : Fibre B p)
    (hf : Set.Finite {Q : s.points | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic)
      (T : W.toAffine.Point) (_ : addOrderOf T = n) (u : Fin (p+1) → W.toAffine.Point)
      (hu : Directions p u), s.red (total P p a W T u hu) = Q}) :
    ∃ R : Tate.Points B.model, ∀ (W : WeierstrassCurve Tate.K) [W.IsElliptic]
      (T : W.toAffine.Point), addOrderOf T = n →
      ∀ (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u),
      total P p a W T u hu = R := by
  obtain ⟨L⟩ := some_eval
  obtain ⟨R,h⟩ := ctotal_constant P hn p hc a
    (fun V _ => ctotal_algebraic P hn hc a s hf V)
  let good (Q : Tate.Points B.model) :=
    L.Rel (W := fun _ => B.model⁄Tate.K) (V := B.model⁄ℂ) (fun _ => Q) R
  have hg (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
      (ht : addOrderOf T = n) (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u) :
      good (total P p a W T u hu) := by
    let V := L.curve (fun _ => W)
    let : V.IsElliptic := L.curve_elliptic _
    obtain ⟨U,hU⟩ := L.rel_exists (W := fun _ => W) (V := V) rfl (fun _ => T)
    choose v hv using fun j => L.rel_exists (W := fun _ => W) (V := V) rfl (fun _ => u j)
    have hv' := (Eval.directions (v := fun _ => u) hv).mpr (Eventually.of_forall fun _ => hu)
    have ho := (hU.order hn).mpr (Eventually.of_forall fun _ => ht)
    have he := rel_total P hc a hU (fun _ => ht) ho (v := fun _ => u) hv (fun _ => hu) hv'
    rwa [h V _ U ho v hv'] at he
  by_cases hex : ∃ Q, good Q
  · obtain ⟨Q,hQ⟩ := hex
    exact ⟨Q,fun W _ T ht u hu => (((hg W T ht u hu).eq hQ).mp rfl).exists.choose_spec⟩
  exact ⟨0,fun W _ T ht u hu => False.elim (hex ⟨_,hg W T ht u hu⟩)⟩

open Descent in
/-- A single eventual threshold, uniform in the marked curve and the chosen fibre.
The additive constant allows an arbitrary normalization of the parametrization. -/
theorem trace_law (hn : n ≠ 0) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime] (s : Fibre B p), ∃ R : Tate.Points B.model,
      ∀ (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point), addOrderOf T = n →
        ∀ w : ZMod (p+1) ≃ Lines W p,
          (∑ i, neighbor P W T (w i)) = fibreTrace s • P.overQbar W T + R := by
  obtain ⟨N,hN⟩ := total_finite P hn
  refine ⟨max N n, ?_⟩
  intro p hp inst s
  have hc := inst.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (lt_of_le_of_lt (le_max_right _ _) hp))
  obtain ⟨R,h⟩ := total_constant P hn hc _ s (hN p (lt_of_le_of_lt (le_max_left _ _) hp) s)
  exact ⟨R,neighbor_sum P hc _ R h⟩

#print axioms trace_law
#print axioms rel_total
#print axioms ctotal_algebraic
end PrimeTwists.Hecke
