import XDistinct
import XPaint
import MarkRegular

/-!
# The affine coordinates of the level-eleven marking

The division polynomials express the normalized gaps at 3T and 4T
in the seven input coordinates. Distinctness on exact order eleven
keeps every denominator nonzero, including the factor 1 − b.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic.Specialize PrimeTwists.Congruent WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

theorem base_eq (K : Type) [Field K] [Algebra ℚ K] : base K = E.model⁄K := by
  ext <;> norm_num [base, E, ShortCurve.model]

private theorem regular_gap (j : ℕ) (hj : ¬ 11 ∣ j) : Regular 11 (fun _ T => gap T j) := by
  have hx : Regular 11 (fun _ T => T.xCoord) := by
    simpa only [one_smul] using regular_x 11 1 (by decide)
  exact ((regular_x 11 j hj).sub hx).div ((regular_x 11 2 (by decide)).sub hx)
    (fun _ _ T ht => gap_denom_ne T ht)

private theorem regular_coordinates :
    Regular 11 (fun _ T => x11 (gap T 3) (gap T 4)) ∧
    Regular 11 (fun _ T => y11 (gap T 3) (gap T 4)) := by
  have ha := regular_gap 3 (by decide)
  have hb := regular_gap 4 (by decide)
  have h1 : Regular 11 (fun _ _ => 1) := by simpa using regular_nat 11 1
  have h2 : Regular 11 (fun _ _ => 2) := by simpa using regular_nat 11 2
  have h3 : Regular 11 (fun _ _ => 3) := by simpa using regular_nat 11 3
  have h4 : Regular 11 (fun _ _ => 4) := by simpa using regular_nat 11 4
  have h12 : Regular 11 (fun _ _ => 12) := by simpa using regular_nat 11 12
  have h36 : Regular 11 (fun _ _ => 36) := by simpa using regular_nat 11 36
  have h108 : Regular 11 (fun _ _ => 108) := by simpa using regular_nat 11 108
  have hb2 := hb.mul hb
  have hnum := ((((h2.mul hb2).mul ha).sub h1).add (h3.mul hb)).sub (h4.mul hb2)
  simp only [x11, y11, sq]
  refine ⟨(h36.mul (h1.sub hb)).sub h12, h108.mul (hnum.div (h1.sub hb) ?_)⟩
  exact fun _ _ T ht => sub_ne_zero.mpr (gap_ne_one T ht (j := 4) (by decide) (by decide)).symm

/-- Transfer the affine marking to the rational short model. -/
def complexPaint (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) :
    (E.model⁄ℂ).toAffine.Point :=
  AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point) (base_eq ℂ)
    (paint (gap T 3) (gap T 4))

private theorem cast_coordinates {W V : WeierstrassCurve ℂ} (e : W = V)
    {x y : ℂ} (h : W.toAffine.Nonsingular x y) :
    let Q := AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point)
      e (Point.some x y h)
    Q ≠ 0 ∧ Q.xCoord = x ∧ Q.yCoord = y := by
  subst V
  exact ⟨Point.some_ne_zero h, rfl, rfl⟩

private theorem paint_coordinates (W : WeierstrassCurve ℂ) (T : W.toAffine.Point)
    (h : valid (gap T 3) (gap T 4)) :
    complexPaint W T ≠ 0 ∧ (complexPaint W T).xCoord = x11 (gap T 3) (gap T 4) ∧
      (complexPaint W T).yCoord = y11 (gap T 3) (gap T 4) := by
  have : (base ℂ).IsElliptic := by rw [base_eq]; infer_instance
  rw [complexPaint, paint_eq h]
  exact cast_coordinates (base_eq ℂ) (paint_nonsingular h)

theorem paint_charts :
    ∃ S : Set Chart, Covers S 11 ℂ ∧
      ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
        addOrderOf T = 11 → Shows S W T (complexPaint W T) := by
  obtain ⟨⟨a, b, hx⟩, ⟨c, d, hy⟩⟩ := regular_coordinates
  apply regular_charts (B := E) complexPaint
    (fun W _ T ht => (paint_coordinates W T (valid_mark two_ne_zero ht)).1)
  · refine ⟨a, b, ?_⟩
    intro W _ T ht
    simp only [(paint_coordinates W T (valid_mark two_ne_zero ht)).2.1]
    exact hx W T ht
  · refine ⟨c, d, ?_⟩
    intro W _ T ht
    simp only [(paint_coordinates W T (valid_mark two_ne_zero ht)).2.2]
    exact hy W T ht

#print axioms base_eq
#print axioms paint_charts

end PrimeTwists.Marked11
