import QRGenus
import ModularData
import OneSeed
import ECOneMap
import StandardCounts

/-!
# Arithmetic descent from a single rational map

A rational map and one surviving genus sum suffice. The analytic route below is used only to obtain that sum.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Varying ComplexAdic
open scoped Classical NumberField WeierstrassCurve OrderTate

variable {B : ShortCurve} {D d : ℤ}

/-- Both proportions from a single rational map and one nontorsion sum.
No rank theorem or analytic assumption is used in this implication. -/
theorem from_map (hnf : NewformInput embedding)
    (P : Parameter B (conductor B))
    (S : Sheet B D d) (hy : addOrderOf (S.value P.system) = 0) :
    SignedSilverman B := by
  have hx : Parametrizes B P P.system := fun _ _ _ _ => by rw [P.system_eq]
  have hb : 2 < d.natAbs := by have := S.h.modd.eq; have := S.h.other; omega
  exact from_one_class hnf P.specialize.cm.split P.specialize.cm.reduction
    (genus_bound P hx) S hb hy

theorem seed_sheet {X : Images} (newform : EllipticModularity conductor)
    (reduction : ReductionInput conductor (collection X))
    (split : Seed.SplitNonvanishing conductor) (height : Rankin.HeightFormula conductor (collection X))
    (E : ShortCurve) :
    ∃ D d : ℤ, ∃ S : Sheet E D d, 2 < d.natAbs ∧ addOrderOf (S.value X) = 0 := by
  obtain ⟨D,d,-,-,hb,Y,hY,hz⟩ := initial_pair newform reduction split height E
  obtain ⟨S,R,Z,a,rfl⟩ := hY
  have hh : addOrderOf (S.value X) = 0 := by rwa [S.value_eq R X, Z.h]
  exact ⟨_,_,S,hb,hh⟩

/-- Only the choice of the first nontorsion point uses analytic input. -/
theorem both_from_periods (hnf : NewformInput embedding) (modular : PrimeModularity)
    (h : Elliptic.Specialize.GrossZagier) (B : ShortCurve) : SignedSilverman B := by
  choose P hp using h
  let X : Images := fun B => (P B).images
  obtain ⟨cm,hg⟩ := images_for P hp
  have hr : GenusBound B X := genus_bound (P B) (fun _ _ _ _ => rfl)
  let a := artin cm.cm.split
  have hn := modularity modular
  obtain ⟨D,d,S,hb,hy⟩ := seed_sheet hn
    (reduction_of_geometry a (geometry cm.cm.reduction)) (Moment.nonvanishing hn)
    (height (height_of_derivative a hg)) B
  exact from_one_class hnf (cm B).cm.split (cm B).cm.reduction hr S hb hy

#print axioms from_map
#print axioms seed_sheet
#print axioms both_from_periods
end PrimeTwists.Descent
