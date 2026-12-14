import ModularData
import PairedRanks

/-!
# A rank bound from the derivative of the product

A nonzero derivative at the center rules out a simultaneous zero. Any
factor vanishing there has a simple zero. The low-rank implication thus
bounds the sum of the two ranks without prescribing either root number.
-/

namespace PrimeTwists.Canonical
open scoped Classical WeierstrassCurve
open GenusInduction

private theorem central_rank (low : RankZeroOne) {E : ShortCurve} {f : ℂ → ℂ}
    (hf : Continues E f) (hv : f 1 ≠ 0) : E.rank = 0 := by
  have ho := (hf.analyticAt 1).analyticOrderAt_eq_zero.mpr hv
  have hr := (low E f hf 0 (by decide) (by simpa using ho)).1
  rw [ShortCurve.rank, ← Module.finrank_eq_rank, hr, Nat.cast_zero]

private theorem simple_rank (low : RankZeroOne) {E : ShortCurve} {f : ℂ → ℂ}
    (hf : Continues E f) (hv : f 1 = 0) (hder : deriv f 1 ≠ 0) : E.rank = 1 := by
  have ho := (simple_zero_iff (hf.analyticAt 1)).mpr ⟨hv, hder⟩
  have hr := (low E f hf 1 le_rfl (by simpa using ho)).1
  rw [ShortCurve.rank, ← Module.finrank_eq_rank, hr, Nat.cast_one]

theorem product_rank_bound (low : RankZeroOne) {E F : ShortCurve}
    {f g : ℂ → ℂ} (hf : Continues E f) (hg : Continues F g)
    (hder : deriv (fun s => f s * g s) 1 ≠ 0) : E.rank + F.rank ≤ 1 := by
  rw [deriv_fun_mul (hf.analyticAt 1).differentiableAt (hg.analyticAt 1).differentiableAt]
    at hder
  by_cases h : f 1 = 0
  · rw [h, zero_mul, add_zero, mul_ne_zero_iff] at hder
    rw [simple_rank low hf h hder.1, central_rank low hg hder.2, add_zero]
  rw [central_rank low hf h, zero_add]
  by_cases h' : g 1 = 0
  · rw [h', mul_zero, zero_add, mul_ne_zero_iff] at hder
    exact (simple_rank low hg h' hder.2).le
  rw [central_rank low hg h']
  exact zero_le_one

/-- The criterion on individual class images applies to every non-torsion
genus sum in the collection, including sums for curves with CM. -/
theorem derivative_bound {X : Images} (modular : PrimeModularity) (a : Artin X)
    (gz : DerivativeLaw X) (low : RankZeroOne) (B : ShortCurve) :
    Varying.RankBound B (collection X) := by
  obtain ⟨w, hw⟩ := (modularity modular).signs
  obtain ⟨L, hL, _⟩ := hw.modular.exists_L
  have hgz := (height (height_of_derivative a gz)).grossZagier hw (fun _ => rfl) L hL
  intro D d h Y hY hy hD hd
  have hram := genus_unramified Y.qD Y.qd h.modD h.modd h.cop
  have hsur := Y.qD.genus_surjective Y.qd (Int.squarefree_natAbs.mpr h.fixed)
    (Int.squarefree_natAbs.mpr h.varying) ((by decide : 1 < 2).trans h.big) h.other
  have hh := hgz B D d hD hd h Y hY hram hsur
    ⟨genus_induction _ _ (h.imag.trans (by decide))⟩
  exact product_rank_bound low (hL _) (hL _) ((Y.criterion hh).mp hy)

#print axioms product_rank_bound
#print axioms derivative_bound

end PrimeTwists.Canonical
