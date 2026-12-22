import UpperCount
import DescentKummer

/-! # Ordinary labels

The two excluded loci suffice for the rational stabilizer calculation
and for separation of the last two marked abscissas. -/

noncomputable section
open scoped Classical WeierstrassCurve
open WeierstrassCurve
namespace TwoMarked.UpperBound
open Selmer Selmer.Descent
variable {x : Label}

theorem noTwo_of_irred (hr : ¬ Reducible x) (P : Rational x) (h : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨z,y,hzy⟩
  · rfl
  rw [← eq_neg_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq] at h
  exfalso
  apply hr
  refine ⟨z,?_⟩
  have he := (Affine.equation_iff _ _).mp hzy.1
  have hn := h.2
  simp only [Affine.negY,cubic,curve,model,third,
    WeierstrassCurve.baseChange,WeierstrassCurve.map,algebraMap_int_eq,eq_intCast] at he hn ⊢
  push_cast at he hn ⊢
  linear_combination -he + (2*y+x.1*z+x.2.1)/4*hn

theorem separate_of_distinct (h : ¬ Repeated x) : x.2.2.1 + 2*x.2.2.2 ≠ 0 :=
  fun he => h (Or.inr (Or.inr (by unfold third; omega)))

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.noTwo_of_irred
#print axioms TwoMarked.UpperBound.separate_of_distinct
