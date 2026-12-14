import XMapBase
import XCharts
import XIso

/-!
# The explicit level-eleven parametrization

The affine chart gives the point on the marked curve. Multiplication
by five removes the dependence on the generator of the cyclic subgroup.
Using projective addition keeps the map defined above the origin as well.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic.Specialize TauCeti Isogeny
open scoped Classical WeierstrassCurve

private theorem out_charts :
    ∃ S : Set Chart, Covers S 11 ℂ ∧
      ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
        addOrderOf T = 11 → Shows S W T
          (AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point)
            (base_eq ℂ) (out T)) := by
  obtain ⟨S, hc, hr⟩ := paint_charts
  obtain ⟨S', hc', hr'⟩ := nsmul_charts complexPaint hc hr 5
  refine ⟨S', hc', ?_⟩
  intro W _ T ht
  rw [out, map_nsmul]
  exact hr' W T ht

/-- A generator-independent rational map to the short curve of level eleven. -/
def param11 : Parameter E 11 where
  charts := out_charts.choose
  covers := out_charts.choose_spec.1
  value _ _ T := AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point)
    (base_eq ℂ) (out T)
  regular := out_charts.choose_spec.2
  generator W _ T ht k hk := by
    have : (base ℂ).IsElliptic := by rw [base_eq]; infer_instance
    rw [out_gen T ht k hk]
  iso V W _ _ e he T ht := by
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom, out_iso e he T ht]

theorem param11_value (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point) :
    param11.value W T =
      AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point)
        (base_eq ℂ) (out T) := rfl

#print axioms param11
#print axioms param11_value

end PrimeTwists.Marked11
