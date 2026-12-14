import FTBase

/-!
# Local holomorphic group laws in homogeneous coordinates

The two Bosma–Lenstra addition formulas cover every pair of smooth points.
At each pair use a nonvanishing formula on a neighborhood of its representatives.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open WeierstrassCurve WeierstrassCurve.Projective Filter Elliptic.Specialize
open scoped Classical WeierstrassCurve WeierstrassCurve.Projective Topology

variable {W : WeierstrassCurve ℂ}

private theorem analytic_coord (i : Fin 3) (x : Triple) :
    AnalyticAt ℂ (fun z : Triple => z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _

attribute [local fun_prop] analyticAt_fst analyticAt_snd analytic_coord

private theorem analytic_neg (r : Triple) : AnalyticAt ℂ W.toProjective.neg r := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, neg_X, neg_Y, neg_Z, negY] <;> fun_prop

private theorem analytic_addXYZ (u : Triple × Triple) :
    AnalyticAt ℂ (fun z : Triple × Triple => W.toProjective.addXYZ z.1 z.2) u := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, addXYZ_X, addXYZ_Y, addXYZ_Z,
      addX, addY, negAddY, addZ, negY, Matrix.cons_val] <;> fun_prop

private theorem analytic_dblAddXYZ (u : Triple × Triple) :
    AnalyticAt ℂ (fun z : Triple × Triple => W.toProjective.dblAddXYZ z.1 z.2) u := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dblAddXYZ_X, dblAddXYZ_Y, dblAddXYZ_Z,
      dblAddX, dblAddY, dblAddZ] <;> fun_prop

private theorem nonsingular {P : W.toAffine.Point} {r : Triple}
    (h : Represents P r) : W.toProjective.Nonsingular r := by
  rw [← nonsingularLift_iff, ← Represents.iff_class.mp h]
  exact P.toProjective.nonsingular

private theorem class_add {P Q : W.toAffine.Point} {r t : Triple}
    (hr : Represents P r) (ht : Represents Q t) :
    (P + Q).toProjective.point = ⟦W.toProjective.add r t⟧ := by
  change ((Projective.Point.toAffineAddEquiv W.toProjective).symm (P + Q)).point = _
  rw [map_add, Projective.Point.add_point]
  change W.toProjective.addMap P.toProjective.point Q.toProjective.point = _
  rw [Represents.iff_class.mp hr, Represents.iff_class.mp ht, addMap_eq]

/-- A single analytic formula for the sum works on nearby representative pairs,
including when the two input points coincide. -/
theorem analytic_add_at (P Q : W.toAffine.Point) (r t : Triple)
    (hr : Represents P r) (ht : Represents Q t) :
    ∃ F : Triple × Triple → Triple, AnalyticAt ℂ F (r,t) ∧
      ∀ᶠ z in 𝓝 (r,t), ∀ A B : W.toAffine.Point, Represents A z.1 →
        Represents B z.2 → Represents (A + B) (F z) := by
  rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero (nonsingular hr) (nonsingular ht) with h | h
  · have ha := analytic_addXYZ (W := W) (r,t)
    refine ⟨_, ha, ?_⟩
    filter_upwards [ha.continuousAt.eventually_ne h] with z hz
    intro A B hA hB
    change W.toProjective.addXYZ z.1 z.2 ≠ 0 at hz
    have H := class_add hA hB
    rw [add_of_addXYZ_ne_zero hz] at H
    exact Represents.iff_class.mpr H
  · have ha := analytic_dblAddXYZ (W := W) (r,t)
    refine ⟨_, ha, ?_⟩
    filter_upwards [ha.continuousAt.eventually_ne h] with z hz
    intro A B hA hB
    change W.toProjective.dblAddXYZ z.1 z.2 ≠ 0 at hz
    exact Represents.iff_class.mpr ((class_add hA hB).trans
      (Quotient.sound (dblAddXYZ_equiv_add (nonsingular hA) (nonsingular hB) hz)).symm)

namespace HolAt

variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup A'] [NormedSpace ℂ A']
  {f g : A → W.toAffine.Point} {x : A}

theorem const (P : W.toAffine.Point) (x : A) : HolAt (fun _ => P) x := by
  obtain ⟨r, hr⟩ := Quotient.exists_rep P.toProjective.point
  exact ⟨fun _ => r, analyticAt_const, Eventually.of_forall fun _ => Represents.iff_class.mpr hr.symm⟩

theorem comp {g : A' → A} {x : A'} (hf : HolAt f (g x)) (hg : AnalyticAt ℂ g x) :
    HolAt (fun y => f (g y)) x := by
  obtain ⟨r, hr, hfr⟩ := hf
  exact ⟨r ∘ g, hr.comp hg, hg.continuousAt.eventually hfr⟩

theorem add (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun y => f y + g y) x := by
  obtain ⟨r, hr, hfr⟩ := hf
  obtain ⟨t, ht, hgt⟩ := hg
  obtain ⟨F, hF, hsum⟩ := analytic_add_at (f x) (g x) (r x) (t x)
    hfr.self_of_nhds hgt.self_of_nhds
  have hpair := hr.prod ht
  refine ⟨fun y => F (r y, t y), hF.fun_comp (f := fun y => (r y, t y)) hpair, ?_⟩
  filter_upwards [hfr, hgt, hpair.continuousAt.eventually hsum] with y hfy hgy hxy
  exact hxy (f y) (g y) hfy hgy

theorem neg (hf : HolAt f x) : HolAt (fun y => -f y) x := by
  obtain ⟨r, hr, hfr⟩ := hf
  refine ⟨W.toProjective.neg ∘ r, (analytic_neg _).comp hr, ?_⟩
  filter_upwards [hfr] with y hfy
  apply Represents.iff_class.mpr
  change ((Projective.Point.toAffineAddEquiv W.toProjective).symm (-f y)).point = _
  rw [map_neg, Projective.Point.neg_point]
  change W.toProjective.negMap (f y).toProjective.point = _
  rw [Represents.iff_class.mp hfy, negMap_eq]
  rfl

theorem sub (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end HolAt

#print axioms analytic_add_at
#print axioms HolAt.const
#print axioms HolAt.comp
#print axioms HolAt.add
#print axioms HolAt.neg
#print axioms HolAt.sub

end PrimeTwists.ModularMap
