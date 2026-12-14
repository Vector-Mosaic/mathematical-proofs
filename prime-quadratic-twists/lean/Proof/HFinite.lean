import HSpecial
import HBadQuotient
import HBad
import ECParamSpecialization

/-!
# Finite image of the reduced Hecke difference

When the source has integral invariant the difference reduces to zero.
Otherwise all cyclic quotients have nonintegral invariant as well. Hence
every term of the difference belongs to one finite set at this place.
The prime bound is chosen before the place or any of the marked pairs.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Descent Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n : ℕ}

/-- At every sufficiently large prime and every chosen place above it,
the reduced Hecke difference takes only finitely many values on marked
curves, with all choices of the cyclic directions allowed. -/
theorem total_finite (P : Parameter B n) (hn : n ≠ 0) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime] (s : Fibre B p),
      Set.Finite {Q : s.points | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic)
        (T : W.toAffine.Point) (_ : addOrderOf T = n) (u : Fin (p+1) → W.toAffine.Point)
        (hu : Directions p u), s.red (total P p (fibreTrace s) W T u hu) = Q} := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨N,hN⟩ := bad_finite P hn
  obtain ⟨b,hb,cover⟩ := spread_cover P.covers
  refine ⟨max (max N b) (max n 3), ?_⟩
  intro p hp hp' s
  have hp3 : 3 < p := by omega
  have hc : p.Coprime n := hp'.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (by omega))
  have hb' : (b : s.field) ≠ 0 := fun hz =>
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb) (show b < p by omega)
      ((CharP.cast_eq_zero_iff s.field p b).mp hz)
  obtain ⟨v,hv⟩ := P.make_values s hc (cover s.field hb')
  let S := {Q : s.points | ∃ (W : WeierstrassCurve Tate.K) (_h : W.IsElliptic)
    (T : W.toAffine.Point), addOrderOf T = n ∧ 1 < s.v W.j ∧ s.red (P.overQbar W T) = Q}
  have : Finite S := hN p (by omega) s
  -- This finite product allows all p+1 quotients to vary independently.
  let combine : S × (Fin (p+1) → S) → s.points :=
    fun z => (∑ i, (z.2 i).val) - fibreTrace s • z.1.val
  refine ((Set.finite_range combine).insert 0).subset ?_
  rintro _ ⟨W,hW,T,ht,u,hu,rfl⟩
  rcases le_or_gt (s.v W.j) 1 with hj | hj
  · exact Or.inl (total_red s hp3 hc P v hv W hj T ht u hu)
  · have mem (i : Fin (p+1)) : s.red (P.overQbar (quotient W (u i) (hu.1 i))
        ((projection W (u i) (hu.1 i)).toPointHom T)) ∈ S := by
      refine ⟨_, inferInstance, _, ?_, bad_quotient s hp3 W (u i) (hu.1 i) hj, rfl⟩
      rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
      exact preserved_order _ (by rw [projection_degree]; exact hc) T ht
    have orig : s.red (P.overQbar W T) ∈ S := ⟨W, hW, T, ht, hj, rfl⟩
    refine Or.inr ⟨(⟨_, orig⟩, fun i => ⟨_, mem i⟩), ?_⟩
    rw [total, map_sub, map_sum, map_zsmul]

#print axioms total_finite

end PrimeTwists.Hecke
