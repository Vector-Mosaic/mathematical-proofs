import TwoChart
import TwoGenerator
import TwoIso

/-!
# A rational map from cyclic pairs of level 32 to the congruent number curve
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

open Elliptic.Specialize

private theorem coordinates {u v w : ℂ} (h : Tower u v w) :
    ((v+4)*v*(u-4)/(8*w*(u+4)))^2 = (v/4)^3 - v/4 := by
  have hu : u + 4 ≠ 0 := by
    intro hz
    exact mul_ne_zero h.first (pow_ne_zero 2 h.middle) (h.left.trans (by rw [hz, zero_pow two_ne_zero]))
  have hw := h.last
  field_simp
  linear_combination -64*v^2*(u-4)^2*h.right - 1024*v*w^2*h.left

theorem nonsingular32 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = 32) :
    (E.model⁄ℂ).toAffine.Nonsingular (x32 W T) (y32 W T) := by
  rw [← equation_iff_nonsingular, equation_iff]
  simp [E, ShortCurve.model, ← sub_eq_add_neg]
  exact coordinates (tower W T ht)

def image32 (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) : (E.model⁄ℂ).toAffine.Point :=
  if h : (E.model⁄ℂ).toAffine.Nonsingular (x32 W T) (y32 W T) then
    Point.some _ _ h else 0

theorem image_coords (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = 32) :
    image32 W T ≠ 0 ∧ (image32 W T).xCoord = x32 W T ∧ (image32 W T).yCoord = y32 W T := by
  rw [image32,dite_eq_left (nonsingular32 W T ht)]
  exact ⟨Point.some_ne_zero _,rfl,rfl⟩

private theorem image_eq (W V : WeierstrassCurve ℂ)
    (T : W.toAffine.Point) (U : V.toAffine.Point)
    (h : x32 W T = x32 V U ∧ y32 W T = y32 V U) :
    image32 W T = image32 V U := by
  unfold image32
  rw [h.1,h.2]

private theorem charts32 :
    ∃ S : Set Chart, Covers S 32 ℂ ∧
      ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
        addOrderOf T = 32 → Shows S W T (image32 W T) := by
  obtain ⟨⟨a,b,hx⟩,⟨c,d,hy⟩⟩ := regular32 tower
  apply regular_charts (B := E) image32 (fun W _ T ht => (image_coords W T ht).1)
  · refine ⟨a,b,?_⟩
    intro W _ T ht
    simp only [(image_coords W T ht).2.1]
    exact hx W T ht
  · refine ⟨c,d,?_⟩
    intro W _ T ht
    simp only [(image_coords W T ht).2.2]
    exact hy W T ht

/-- Explicit level-32 parametrization. Its two coordinates suffice
on the entire open modular curve. -/
def param32 : Parameter E 32 where
  charts := charts32.choose
  covers := charts32.choose_spec.1
  value W _ T := image32 W T
  regular := charts32.choose_spec.2
  generator W _ T ht k hk := image_eq _ _ _ _ (generator32 ht hk)
  iso V W _ _ φ hd T ht := by
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact image_eq _ _ _ _ (iso32 φ hd _ ht)

#print axioms param32

end PrimeTwists.Congruent
