import HAnalytic
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.TopologicalAddGroup

open WeierstrassCurve WeierstrassCurve.Projective Filter
open scoped Classical WeierstrassCurve WeierstrassCurve.Projective Topology

namespace PrimeTwists.Hecke

open Elliptic.Specialize

namespace Lifted

variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
  {W : WeierstrassCurve ℂ} {f g : A → W.toAffine.Point}

theorem const (P : W.toAffine.Point) : Lifted (fun _ : A => P) := by
  intro x
  obtain ⟨r, hr⟩ := Quotient.exists_rep P.toProjective.point
  exact ⟨fun _ => r, continuousAt_const, Eventually.of_forall fun _ => Represents.iff_class.mpr hr.symm⟩

theorem comp (hf : Lifted f) {g : A' → A} (hg : Continuous g) :
    Lifted (fun x => f (g x)) := by
  intro x
  obtain ⟨r, hr, hfr⟩ := hf (g x)
  exact ⟨r ∘ g, hr.comp hg.continuousAt, hg.continuousAt.eventually hfr⟩

private theorem nonsingular {P : W.toAffine.Point} {r : Fin 3 → ℂ}
    (h : Represents P r) : W.toProjective.Nonsingular r := by
  rw [← nonsingularLift_iff, ← Represents.iff_class.mp h]
  exact P.toProjective.nonsingular

private theorem class_add {P Q : W.toAffine.Point} {r t : Fin 3 → ℂ}
    (hr : Represents P r) (ht : Represents Q t) :
    (P + Q).toProjective.point = ⟦W.toProjective.add r t⟧ := by
  change ((Projective.Point.toAffineAddEquiv W.toProjective).symm (P + Q)).point = _
  rw [map_add, Projective.Point.add_point]
  change W.toProjective.addMap P.toProjective.point Q.toProjective.point = _
  rw [Represents.iff_class.mp hr, Represents.iff_class.mp ht, addMap_eq]

/-- Use whichever of the two Bosma–Lenstra addition laws is nonzero at x.
Continuity makes the same law valid throughout a neighborhood of x. -/
theorem add (hf : Lifted f) (hg : Lifted g) : Lifted (fun x => f x + g x) := by
  intro x
  obtain ⟨r, hr, hfr⟩ := hf x
  obtain ⟨t, ht, hgt⟩ := hg x
  have hpair := hr.prodMk ht
  rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero (nonsingular hfr.self_of_nhds)
      (nonsingular hgt.self_of_nhds) with h | h
  · have hu := (continuous_addXYZ (W' := W.toProjective)).continuousAt.comp hpair
    refine ⟨_, hu, ?_⟩
    filter_upwards [hfr, hgt, hu.eventually_ne h] with y hfy hgy hne
    change W.toProjective.addXYZ (r y) (t y) ≠ 0 at hne
    have H := class_add hfy hgy
    rw [add_of_addXYZ_ne_zero hne] at H
    exact Represents.iff_class.mpr H
  · have hu := (continuous_dblAddXYZ (W' := W.toProjective)).continuousAt.comp hpair
    refine ⟨_, hu, ?_⟩
    filter_upwards [hfr, hgt, hu.eventually_ne h] with y hfy hgy hne
    change W.toProjective.dblAddXYZ (r y) (t y) ≠ 0 at hne
    exact Represents.iff_class.mpr ((class_add hfy hgy).trans
      (Quotient.sound (dblAddXYZ_equiv_add (nonsingular hfy) (nonsingular hgy) hne)).symm)

theorem neg (hf : Lifted f) : Lifted (fun x => -f x) := by
  intro x
  obtain ⟨r, hr, hfr⟩ := hf x
  refine ⟨W.toProjective.neg ∘ r, Projective.continuous_neg.continuousAt.comp hr, ?_⟩
  filter_upwards [hfr] with y hfy
  apply Represents.iff_class.mpr
  change ((Projective.Point.toAffineAddEquiv W.toProjective).symm (-f y)).point = _
  rw [map_neg, Projective.Point.neg_point]
  change W.toProjective.negMap (f y).toProjective.point = _
  rw [Represents.iff_class.mp hfy, negMap_eq]
  rfl

theorem sub (hf : Lifted f) (hg : Lifted g) : Lifted (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem nsmul (hf : Lifted f) (n : ℕ) : Lifted (fun x => n • f x) := by
  induction n with
  | zero => simpa only [zero_nsmul] using (const (A := A) (0 : W.toAffine.Point))
  | succ n ih => simpa only [succ_nsmul] using ih.add hf

theorem zsmul (hf : Lifted f) (n : ℤ) : Lifted (fun x => n • f x) := by
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hf.nsmul m
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1 : ℕ) : ℤ) by omega]
    simpa only [neg_smul, natCast_zsmul] using (hf.nsmul (m+1)).neg

theorem sum_finset {ι : Type*} (s : Finset ι) {u : ι → A → W.toAffine.Point}
    (hu : ∀ i, Lifted (u i)) : Lifted (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (A := A) (0 : W.toAffine.Point))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih

theorem sum {ι : Type*} [Fintype ι] {u : ι → A → W.toAffine.Point}
    (hu : ∀ i, Lifted (u i)) : Lifted (fun x => ∑ i, u i x) :=
  sum_finset Finset.univ hu

#print axioms const
#print axioms comp
#print axioms add
#print axioms neg
#print axioms sub
#print axioms zsmul
#print axioms sum

end Lifted
end PrimeTwists.Hecke
