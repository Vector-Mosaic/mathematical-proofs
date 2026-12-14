import HList
import HUCurve
import HUAdd
import HUPoint
import HVeluFacts
import HDirections

/-!
# Evaluation of normalized cyclic quotients

The kernel test uses only the first p multiples of its generator. Off
the kernel, both Vélu sums commute with evaluation. Lifting a preimage
of each affine point of the complex quotient then determines its entire
Weierstrass equation. The kernel test also handles the origin directly.
-/

noncomputable section
namespace PrimeTwists.Hecke.Eval

open Filter TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {L : Eval} {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}
  [∀ i, (W i).IsElliptic] [V.IsElliptic] {p : ℕ} [Fact p.Prime]
  {U T : ∀ i, (W i).toAffine.Point} {X Z : V.toAffine.Point}

private theorem outside_test {A : Type} [AddGroup A] {u : A} (hu : addOrderOf u = p) (x : A) :
    x ∉ AddSubgroup.zmultiples u ↔ ∀ k : Fin p, x ≠ k.val • u := by
  have hf : IsOfFinAddOrder u := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p, (Fact.out : p.Prime).pos, by rw [← hu, addOrderOf_nsmul_eq_zero]⟩
  let e := (finCongr hu.symm).trans (finEquivZMultiples hf)
  have he (k : Fin p) : (e k).val = k.val • u := by
    dsimp only [e, Equiv.trans_apply]
    rw [finEquivZMultiples_apply]
    rfl
  constructor
  · intro hn k hk
    rw [hk, ← he k] at hn
    exact hn (e k).property
  · intro hn hx
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    exact hn k ((congrArg Subtype.val hk).symm.trans (he k))

private theorem outside (h : L.Rel U X) (hu : ∀ i, addOrderOf (U i) = p)
    (hx : addOrderOf X = p) (hT : L.Rel T Z) :
    Z ∉ AddSubgroup.zmultiples X ↔ ∀ᶠ i in Ω, T i ∉ AddSubgroup.zmultiples (U i) := by
  simp only [outside_test hx, outside_test (hu _), eventually_all]
  exact forall_congr' fun k =>
    (not_congr (hT.eq (h.nsmul k.val))).trans Ultrafilter.eventually_not.symm

private theorem sum_difference {ι : Type} [Fintype ι] (a b : ι → ℕ → Tate.K)
    (x y : ι → ℂ) (ha : ∀ k, L.e (a k) = x k) (hb : ∀ k, L.e (b k) = y k) :
    L.e (fun i => ∑ k, (a k i - b k i)) = ∑ k, (x k - y k) := by
  have he : (fun i => ∑ k, (a k i - b k i)) = ∑ k, (a k - b k) := by
    funext i
    rw [Finset.sum_apply]
    rfl
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_sub, ha, hb]

private theorem projected_coords (h : L.Rel U X) (hu : ∀ i, addOrderOf (U i) = p)
    (hx : addOrderOf X = p) (hT : L.Rel T Z) (hz : Z ∉ AddSubgroup.zmultiples X) :
    L.e (fun i => ((projection (W i) (U i) (hu i)).toPointHom (T i)).xCoord) =
      ((projection V X hx).toPointHom Z).xCoord ∧
    L.e (fun i => ((projection (W i) (U i) (hu i)).toPointHom (T i)).yCoord) =
      ((projection V X hx).toPointHom Z).yCoord := by
  have he := (outside h hu hx hT).mp hz
  obtain ⟨h₁, h₂⟩ := projection_coords V X hx Z hz
  have hi := fun i => projection_coords (W i) (U i) (hu i) (T i)
  rw [h₁, h₂]
  constructor
  · refine Eq.trans ?_ (sum_difference
      (fun (k : Fin p) i => (T i + k.val • U i).xCoord)
      (fun (k : Fin p) i => (k.val • U i).xCoord) _ _
      (fun k => (hT.add (h.nsmul k.val)).2.2.1) (fun k => (h.nsmul k.val).2.2.1))
    exact (L.eq _ _).mpr (he.mono fun i hne => (hi i hne).1)
  · refine Eq.trans ?_ (sum_difference
      (fun (k : Fin p) i => (T i + k.val • U i).yCoord)
      (fun (k : Fin p) i => (k.val • U i).yCoord) _ _
      (fun k => (hT.add (h.nsmul k.val)).2.2.2) (fun k => (h.nsmul k.val).2.2.2))
    exact (L.eq _ _).mpr (he.mono fun i hne => (hi i hne).2)

private theorem projected_ne_zero (h : L.Rel U X) (hu : ∀ i, addOrderOf (U i) = p)
    (hx : addOrderOf X = p) (hT : L.Rel T Z) :
    (projection V X hx).toPointHom Z ≠ 0 ↔
      ∀ᶠ i in Ω, (projection (W i) (U i) (hu i)).toPointHom (T i) ≠ 0 := by
  simp only [Ne, projection_kills_iff]
  exact outside h hu hx hT

/-- Evaluation preserves the normalized equation of the cyclic quotient. -/
theorem curve_quotient (h : L.Rel U X) (hu : ∀ i, addOrderOf (U i) = p)
    (hx : addOrderOf X = p) :
    L.curve (fun i => quotient (W i) (U i) (hu i)) = quotient V X hx := by
  symm
  apply curve_eq_of_points
  intro P hP
  obtain ⟨Z, rfl⟩ := (projection V X hx).toPointHom_surjective P
  obtain ⟨T, hT⟩ := L.rel_lift h.1 Z
  have hn := (projected_ne_zero h hu hx hT).mp hP
  obtain ⟨he₁, he₂⟩ := projected_coords h hu hx hT
    (mt (projection_kills_iff V X hx Z).mpr hP)
  rw [← he₁, ← he₂]
  apply (L.equation rfl _ _).mpr
  filter_upwards [hn] with i hi
  exact (Point.nonsingular_coords hi).1

/-- Evaluation commutes with the projection on every point, including
those in the kernel. No auxiliary order condition on the point is needed. -/
theorem rel_projection (h : L.Rel U X) (hu : ∀ i, addOrderOf (U i) = p)
    (hx : addOrderOf X = p) (hT : L.Rel T Z) :
    L.Rel (fun i => (projection (W i) (U i) (hu i)).toPointHom (T i))
      ((projection V X hx).toPointHom Z) := by
  have he := curve_quotient h hu hx
  have hn := projected_ne_zero h hu hx hT
  by_cases hz : (projection V X hx).toPointHom Z = 0
  · rw [hz]
    apply (L.rel_zero he).congr
    rw [Ultrafilter.eventually_not] at hn
    exact (of_not_not (mt hn.mpr (not_not.mpr hz))).mono fun _ hi => hi.symm
  exact ⟨he, iff_of_false hz (Ultrafilter.eventually_not.mp (hn.mp hz)),
    projected_coords h hu hx hT (mt (projection_kills_iff V X hx Z).mpr hz)⟩

#print axioms curve_quotient
#print axioms rel_projection

end PrimeTwists.Hecke.Eval
