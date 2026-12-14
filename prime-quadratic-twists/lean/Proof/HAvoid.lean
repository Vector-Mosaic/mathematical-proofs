import ECAway

/-!
# Distinct lifted abscissas outside a finite set of reductions

Choose distinct nonzero residues outside the x-coordinates of the excluded
points. Any affine point over a lift has integral x-coordinate and hence
nonzero reduction. The residue then recovers its reduced x-coordinate.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Elliptic.Specialize WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]

/-- Infinitely many distinct abscissas miss every geometric point reducing into A. -/
theorem avoiding (s : Fibre B p) (A : Set s.points) (ha : Set.Finite A) :
    ∃ x : ℕ → Tate.K, Function.Injective x ∧
      ∀ i, ∀ Y : Tate.Points B.model, s.red Y ∈ A → Y.xCoord ≠ x i := by
  let e := AddEquiv.cast (M := fun W : WeierstrassCurve s.field => W.toAffine.Point) s.eqn
  let bad : Set s.field := insert 0 ((fun Q : s.points => (e.symm Q).xCoord) '' A)
  have hb : bad.Finite := (ha.image _).insert 0
  let a := Set.Infinite.natEmbedding _ hb.infinite_compl
  choose t ht using fun i => residue_surjective (R := s.v.valuationSubring) (a i).val
  refine ⟨fun i => (t i : Tate.K), ?_, ?_⟩
  · intro i j he
    have hij : t i = t j := Subtype.ext he
    apply a.injective
    exact Subtype.ext ((ht i).symm.trans ((congrArg (residue _) hij).trans (ht j)))
  · intro i Y hY hx
    apply (a i).property
    by_cases h : Y = 0
    · rw [h, Point.xCoord_zero] at hx
      have h0 : t i = 0 := Subtype.ext hx.symm
      rw [← ht, h0, map_zero]
      exact Set.mem_insert _ _
    have hY0 : Point.reductionHom s.v Y ≠ 0 := by
      intro hz
      have hpole := ((Point.reductionHom_eq_zero_iff s.v Y).mp hz).resolve_left h
      rw [hx] at hpole
      exact (show s.v (t i : Tate.K) ≤ 1 from (t i).property).not_gt hpole
    obtain ⟨u, _, hu, _, hr, _⟩ := reduce_coords s (W := B.model⁄Tate.K) Y hY0
    have hut : u = t i := Subtype.ext (hu.trans hx)
    refine Set.mem_insert_of_mem _ ⟨s.red Y, hY, ?_⟩
    change (e.symm (e (Point.reductionHom s.v Y))).xCoord = (a i).val
    rw [e.symm_apply_apply, ← hr, hut, ht]

#print axioms avoiding

end PrimeTwists.Hecke
