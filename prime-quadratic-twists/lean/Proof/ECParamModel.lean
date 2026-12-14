import ECCharts
import ECGoodLift

/-!
# Specializing chart values and lifting marked curves

Prime-to-p torsion gives integral coordinates for the seven entries of
the input tuple. The output triple is kept projective, including when
the value specializes to the identity.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p n : ℕ} [Fact p.Prime] {s : Fibre B p}

private theorem coords_map {R L : Type} [CommRing R] [CommRing L] (f : R →+* L)
    (W : WeierstrassCurve R) (x y : R) :
    f ∘ coords W x y = coords (W.map f) (f x) (f y) := by
  funext i
  fin_cases i <;> rfl

private theorem integral_tuple (M : Good s) (T : M.up) (ht : Away p T) :
    ∃ z : Fin 7 → s.v.valuationSubring,
      algebraMap s.v.valuationSubring Tate.K ∘ z = tuple M.W T ∧
      residue _ ∘ z = tuple M.bar (M.red T) := by
  obtain ⟨x,y,hx,hy,kx,ky⟩ :
      ∃ x y : s.v.valuationSubring, algebraMap _ Tate.K x = T.xCoord ∧
        algebraMap _ Tate.K y = T.yCoord ∧ residue _ x = (M.red T).xCoord ∧
        residue _ y = (M.red T).yCoord := by
    by_cases h : M.red T = 0
    · have hz : T = 0 := reduce_zero s (W := M.W) ht h
      rw [h, hz]
      exact ⟨0, 0, map_zero _, map_zero _, map_zero _, map_zero _⟩
    exact reduce_coords s (W := M.W) T h
  refine ⟨coords (integralModel s.v.valuationSubring M.W) x y, ?_, ?_⟩
  · rw [coords_map, ← WeierstrassCurve.baseChange, baseChange_integralModel_eq, hx, hy]
    rfl
  · rw [coords_map, kx, ky]
    rfl

/-- Any chart surviving reduction represents the reduction of the given value. -/
theorem shows_reduce {S : Set Chart} (M : Good s) (T : M.up) (ht : Away p T)
    (Y : Tate.Points B.model) (h : Shows S M.W T Y) :
    Shows S M.bar (M.red T) (s.red Y) := by
  obtain ⟨z,hz,kz⟩ := integral_tuple M T ht
  intro c hc hn
  rw [← kz, ← map_triple] at hn ⊢
  apply specializes_projective s Y _ hn
  rw [map_triple, hz]
  apply h c hc
  intro he
  rw [← hz, ← map_triple] at he
  apply hn
  funext i
  have hx : atTriple c z i = 0 :=
    IsFractionRing.injective s.v.valuationSubring Tate.K ((congrFun he i).trans (map_zero _).symm)
  exact (congrArg (residue _) hx).trans (map_zero _)

/-- A prime-to-p marking lifts with its exact order, including level one. -/
theorem lift_marked (s : Fibre B p) (hc : p.Coprime n)
    (W : WeierstrassCurve s.field) [W.IsElliptic] (T : W.toAffine.Point)
    (ht : addOrderOf T = n) :
    ∃ (M : Good s) (U : M.up) (he : M.bar = W), addOrderOf U = n ∧
      (AddEquiv.cast (M := fun W : WeierstrassCurve s.field => W.toAffine.Point) he)
        (M.red U) = T := by
  obtain ⟨M,hM⟩ := lift_equation s W
  cases hM
  have hn : n • T = 0 := by rw [← ht, addOrderOf_nsmul_eq_zero]
  obtain ⟨U,hU,he⟩ := reduce_surjective s (W := M.W) hc T hn
  refine ⟨M,U,rfl,?_,he⟩
  rw [← reduce_order s (W := M.W) (P := U) ⟨n, hc, hU⟩, he, ht]

#print axioms shows_reduce
#print axioms lift_marked

end PrimeTwists.Elliptic.Specialize
