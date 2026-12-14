import ECAway

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)

namespace Boundary

/-- Evaluate after any coefficient homomorphism, in particular the inclusion
of the valuation ring and reduction to the residue field. -/
private theorem natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Polynomial (Polynomial ℤ)) (x z : R) :
    f (F.eval₂ (aeval x).toRingHom z) = F.eval₂ (aeval (f x)).toRingHom (f z) := by
  have he : f.comp (aeval (R := ℤ) x).toRingHom = (aeval (f x)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_C]
      exact map_intCast f a
    · simp
  rw [eval₂_eq_eval_map, ← eval₂_at_apply, eval₂_eq_eval_map, Polynomial.map_map, he, eval_map]

private theorem specialize (F : Polynomial (Polynomial ℤ)) (x : s.v.valuationSubring)
    (z : Tate.K) (hz : s.v z < 1)
    (he : F.eval₂ (aeval (x : Tate.K)).toRingHom z = 0) :
    ((F.coeff 0).map (algebraMap ℤ s.field)).IsRoot (residue _ x) := by
  let t : s.v.valuationSubring := ⟨z,hz.le⟩
  have ht : residue _ t = 0 := (residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff _ s.v).mpr hz)
  have h : F.eval₂ (aeval x).toRingHom t = 0 := by
    apply Subtype.ext
    change algebraMap s.v.valuationSubring Tate.K (F.eval₂ (aeval x).toRingHom t) =
      algebraMap s.v.valuationSubring Tate.K 0
    rw [natural, map_zero]
    exact he
  have h' := congrArg (residue s.v.valuationSubring) h
  rw [natural, map_zero, ht, eval₂_at_zero] at h'
  rw [Polynomial.IsRoot.def, eval_map]
  exact h'

private theorem nonzero (f : Polynomial ℤ) (hf : f ≠ 0) (hp : f.leadingCoeff.natAbs < p) :
    f.map (algebraMap ℤ s.field) ≠ 0 := by
  intro e
  have h := congrArg (fun g : Polynomial s.field => g.coeff f.natDegree) e
  simp only [coeff_map, coeff_natDegree, coeff_zero] at h
  change (f.leadingCoeff : s.field) = 0 at h
  rw [CharP.intCast_eq_zero_iff s.field p, Int.natCast_dvd] at h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf)) h)

/-- Multiplicity does not matter. Above each allowed abscissa there
are at most two nonzero points, exchanged by inversion. -/
private theorem finite_points {k : Type} [Field k] (W : WeierstrassCurve k)
    (f : Polynomial k) (hf : f ≠ 0) :
    Set.Finite {P : W.toAffine.Point | P = 0 ∨ f.IsRoot P.xCoord} := by
  let S := {P : W.toAffine.Point | P ≠ 0 ∧ f.IsRoot P.xCoord}
  have hs : S.Finite := by
    apply Set.Finite.of_finite_fibers Point.xCoord
    · exact (finite_setOfPred_isRoot hf).subset (by rintro _ ⟨P,hP,rfl⟩; exact hP.2)
    · rintro _ ⟨P,hP,rfl⟩
      exact ((Set.finite_singleton (-P)).insert P).subset (by
        rintro Q ⟨hQ,he⟩
        exact Point.eq_or_eq_neg_of_xCoord_eq hQ.1 hP.1 he)
  apply (hs.insert 0).subset
  intro P hP
  by_cases he : P = 0
  · exact Or.inl he
  · exact Or.inr ⟨he,hP.resolve_left he⟩

end Boundary

/-- A nonvanishing boundary polynomial confines the reductions
with parameter of positive valuation to a finite set of points.
One bound on the rational prime works at every residue place. -/
theorem boundary_finite (X : Set (Tate.Points B.model × Tate.K))
    (F : Polynomial (Polynomial ℤ)) (hf : F.coeff 0 ≠ 0)
    (h : ∀ Y z, (Y,z) ∈ X → F.eval₂ (aeval Y.xCoord).toRingHom z = 0) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact (Nat.Prime p)] (s : Fibre B p),
      Set.Finite {Q : s.points | ∃ Y z, (Y,z) ∈ X ∧ s.v z < 1 ∧ s.red Y = Q} := by
  refine ⟨(F.coeff 0).leadingCoeff.natAbs,?_⟩
  intro p hp _ s
  let e := AddEquiv.cast (M := fun W : WeierstrassCurve s.field => W.toAffine.Point) s.eqn
  let W := (integralModel s.v.valuationSubring (B.model⁄Tate.K)).map (residue _)
  have ht := Boundary.finite_points W _ (Boundary.nonzero s _ hf hp)
  apply (ht.image e).subset
  rintro _ ⟨Y,z,hY,hz,rfl⟩
  refine ⟨Point.reductionHom s.v Y, ?_, rfl⟩
  by_cases he : Point.reductionHom s.v Y = 0
  · exact Or.inl he
  obtain ⟨x,_,hx,_,hr,_⟩ := reduce_coords s (W := B.model⁄Tate.K) Y he
  have hx' := Boundary.specialize s F x z hz (by rw [hx]; exact h Y z hY)
  rw [hr] at hx'
  exact Or.inr hx'

#print axioms boundary_finite
end PrimeTwists.Hecke
