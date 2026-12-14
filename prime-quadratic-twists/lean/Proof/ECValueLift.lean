import ECProjectiveValue

/-!
# Descent and field actions on projective representatives

For a point in the affine chart, dividing its homogeneous coordinates
recovers two elements of the smaller field. The base-change equivalence
for nonsingularity then constructs the point over that field.
-/

noncomputable section

namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

private theorem base_iff {R K L : Type} [Field R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] {E : WeierstrassCurve R} (f : K →ₐ[R] L)
    (z : Fin 3 → K) (P : (E⁄K).toAffine.Point) :
    Represents (Point.map (W' := E) f P) (f ∘ z) ↔ Represents P z := by
  rcases P with _ | ⟨x,y,h⟩
  · simp only [← Point.zero_def, Point.map_zero, Represents.zero, Function.comp_apply,
      ne_eq, map_eq_zero_iff f f.injective]
  · simp only [Point.map_some, Represents.some, Function.comp_apply, ← map_mul,
      ne_eq, map_eq_zero_iff f f.injective]
    have hf : Function.Injective f := f.injective
    rw [hf.eq_iff, hf.eq_iff]

private def ι : Tate.K →ₐ[ℚ] ℂ := IsAlgClosed.lift

def embed (B : ShortCurve) : Tate.Points B.model →+ (B.model⁄ℂ).toAffine.Point :=
  Point.map (W' := B.model) ι

theorem embed_injective (B : ShortCurve) : Function.Injective (embed B) :=
  Point.map_injective (W' := B.model) ι

theorem embed_value {B : ShortCurve} (z : Fin 3 → Tate.K)
    (P : (B.model⁄ℂ).toAffine.Point) (h : Represents P (Tate.embedding ∘ z)) :
    ∃ Q : Tate.Points B.model, embed B Q = P := by
  rcases P with _ | ⟨x,y,hP⟩
  · exact ⟨0, rfl⟩
  obtain ⟨hx, hy, hz⟩ := Represents.some.mp h
  have hX : ι (z 0 / z 2) = x := by
    rw [map_div₀]
    exact (div_eq_iff hz).mpr hx
  have hY : ι (z 1 / z 2) = y := by
    rw [map_div₀]
    exact (div_eq_iff hz).mpr hy
  subst x
  subst y
  exact ⟨Point.some _ _ ((B.model.toAffine.baseChange_nonsingular ι.injective ..).mp hP), rfl⟩

theorem embed_iff {B : ShortCurve} (z : Fin 3 → Tate.K) (P : Tate.Points B.model) :
    Represents (embed B P) (Tate.embedding ∘ z) ↔ Represents P z :=
  base_iff (E := B.model) ι z P

theorem conjugate_iff {B : ShortCurve} (g : GQ) (z : Fin 3 → Tate.K)
    (P : Tate.Points B.model) :
    Represents (Tate.act B.model g P) (g ∘ z) ↔ Represents P z :=
  base_iff (E := B.model) g.toAlgHom z P

theorem frobenius_iff {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    (z : Fin 3 → s.field) (P : s.points) :
    Represents (s.F P) (frobenius s.field p ∘ z) ↔ Represents P z := by
  have he : (frobenius s.field p : s.field → s.field) =
      (FiniteField.frobeniusAlgHom (ZMod p) s.field : s.field → s.field) := by
    rw [FiniteField.coe_frobeniusAlgHom, ZMod.card]
    rfl
  rw [he, Fibre.F, TateReduction.frobeniusPoints_apply]
  exact base_iff (E := s.C) _ z P

#print axioms embed_injective
#print axioms embed_value
#print axioms embed_iff
#print axioms conjugate_iff
#print axioms frobenius_iff

end PrimeTwists.Elliptic.Specialize
