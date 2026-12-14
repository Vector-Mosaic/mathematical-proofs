import HUBase
import HUCurve
import ECParamAlgebraic

/-!
# Complex evaluation of rational charts

A chart nonvanishing on the complex pair is nonzero on a set in the
ultrafilter. Its homogeneous coordinates recover both the origin flag
and the affine coordinates of the image of the marked pair.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize Filter WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {L : Eval} {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}
  {T : ∀ i, (W i).toAffine.Point} {U : V.toAffine.Point}

/-- Evaluate each coefficient polynomial in the product ring first. Both
the projections and the realization commute with this evaluation. -/
private theorem chart_coordinates (h : L.Rel T U) (c : Chart) (j : Fin 3) :
    L.e (fun i => atTriple c (tuple (W i) (T i)) j) = atTriple c (tuple V U) j := by
  let z : Fin 7 → ℕ → Tate.K := fun r i => tuple (W i) (T i) r
  have he : L.e ∘ z = tuple V U := by
    rcases h with ⟨rfl, _, hx, hy⟩
    funext r
    fin_cases r <;> first | rfl | exact hx | exact hy
  have hi : (fun i => atTriple c (tuple (W i) (T i)) j) = atTriple c z j := by
    funext i
    exact (congrFun (map_triple (Pi.evalRingHom (fun _ : ℕ => Tate.K) i) c z) j).symm
  rw [hi]
  exact (congrFun (map_triple L.e c z) j).trans (by rw [he])

/-- A nonzero representative detects the origin through its last coordinate. -/
private theorem infinity_iff {K : Type} [Field K] {A : WeierstrassCurve K}
    {P : A.toAffine.Point} {z : Fin 3 → K} (h : Represents P z) : P = 0 ↔ z 2 = 0 := by
  by_cases hP : P = 0
  · subst P
    exact iff_of_true rfl (Represents.zero.mp h).2.2
  · exact iff_of_false hP ((Represents.of_ne_zero hP).mp h).2.2

/-- Projective evaluation gives the origin and both coordinate identities. -/
private theorem rel_of_triples (hc : L.curve W = V)
    {a : ℕ → Fin 3 → Tate.K} {b : Fin 3 → ℂ}
    (h : ∀ j, L.e (fun i => a i j) = b j)
    (ha : ∀ᶠ i in Ω, Represents (T i) (a i)) (hb : Represents U b) :
    L.Rel T U := by
  have ho : U = 0 ↔ ∀ᶠ i in Ω, T i = 0 := by
    rw [infinity_iff hb, ← h 2, L.vanishes]
    constructor
    · intro h₀
      exact (ha.and h₀).mono fun _ hi => (infinity_iff hi.1).mpr hi.2
    · intro h₀
      exact (ha.and h₀).mono fun _ hi => (infinity_iff hi.1).mp hi.2
  refine ⟨hc, ho, ?_⟩
  by_cases hu : U = 0
  · have hz := ho.mp hu
    rw [hu, Point.xCoord_zero, Point.yCoord_zero, L.vanishes, L.vanishes]
    exact ⟨hz.mono fun i hi => by rw [hi, Point.xCoord_zero],
      hz.mono fun i hi => by rw [hi, Point.yCoord_zero]⟩
  obtain ⟨hx,hy,hn⟩ := (Represents.of_ne_zero hu).mp hb
  have hz := (L.ne_zero _).mp ((h 2).trans_ne hn)
  have hm := (ha.and hz).mono fun i hi =>
    (Represents.of_ne_zero (mt (infinity_iff hi.1).mp hi.2)).mp hi.1
  constructor
  · apply mul_right_cancel₀ hn
    rw [← hx, ← h 0, ← h 2, ← map_mul, L.eq]
    exact hm.mono fun i hi => hi.1.symm
  · apply mul_right_cancel₀ hn
    rw [← hy, ← h 1, ← h 2, ← map_mul, L.eq]
    exact hm.mono fun i hi => hi.2.1.symm

variable {B : ShortCurve} {n : ℕ} [∀ i, (W i).IsElliptic] [V.IsElliptic]

/-- Evaluation of a rational parametrization commutes with passage through the
ultrafilter on marked points of the prescribed exact order. -/
theorem rel_value (P : Parameter B n) (h : L.Rel T U)
    (ht : ∀ i, addOrderOf (T i) = n) (hu : addOrderOf U = n) :
    L.Rel (W := fun _ => B.model⁄Tate.K) (V := B.model⁄ℂ)
      (fun i => P.overQbar (W i) (T i)) (P.value V U) := by
  obtain ⟨c,hc,hn⟩ := P.covers V U hu
  have hv := P.regular V U hu c hc hn
  refine rel_of_triples (L.curve_base B) (a := fun i => atTriple c (tuple (W i) (T i)))
    (chart_coordinates h c) ?_ hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have ha := (L.ne_zero _).mp ((chart_coordinates h c j).trans_ne hj)
  exact ha.mono fun i hi => P.overQbar_spec _ _ (ht i) c hc
    (fun he => hi (congrFun he j))

#print axioms rel_value

end PrimeTwists.Hecke
