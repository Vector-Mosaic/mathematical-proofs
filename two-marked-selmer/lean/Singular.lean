import Mathlib
import TwoMarked

/-! For a fixed triple of coefficients the discriminant has leading term
−27b⁴. Thus removing the singular equations costs at most four last-coordinate
values on each fibre, uniformly over triples and over the region of summation. -/
noncomputable section
open Polynomial

namespace TwoMarked.Singular

def slice (a u v : ℤ) : ℤ[X] :=
  C (-27) * X ^ 4 +
    (-(C a)^4 * ((C a)^2*C v - C a*X*C u - (C u)^2) -
       8 * (2*C u + C a*X)^3 -
       27 * (8*C v*X^2 + 16*(C v)^2) +
       9 * (C a)^2 * (2*C u+C a*X) * (X^2+4*C v))

theorem degree_slice (a u v : ℤ) : (slice a u v).natDegree = 4 := by
  unfold slice
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · rw [natDegree_C_mul (by norm_num : (-27 : ℤ) ≠ 0), natDegree_X_pow]
  · rw [natDegree_C_mul (by norm_num : (-27 : ℤ) ≠ 0), natDegree_X_pow]
    suffices h : _ ≤ 3 from Nat.lt_succ_of_le h
    compute_degree!

theorem eval_slice (a b r s : ℤ) :
    (slice a (r*s + r*(-r-s) + s*(-r-s)) (-(r*s*(-r-s)))).eval b =
      (model (a,b,r,s)).Δ := by
  simp [slice, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, model, third]
  ring

theorem card_bound (a r s : ℤ) (B : Finset ℤ) :
    (B.filter (fun b => (model (a,b,r,s)).Δ = 0)).card ≤ 4 := by
  let f := slice a (r*s + r*(-r-s) + s*(-r-s)) (-(r*s*(-r-s)))
  have hd : f.natDegree = 4 := degree_slice _ _ _
  have hn : f ≠ 0 := by
    intro h
    simp [h] at hd
  refine le_trans (Finset.card_le_card (t := f.roots.toFinset) ?_) ?_
  · intro b hb
    rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
    exact (eval_slice a b r s).trans (Finset.mem_filter.mp hb).2
  · exact f.roots.toFinset_card_le.trans ((card_roots' f).trans hd.le)

end TwoMarked.Singular

#print axioms TwoMarked.Singular.card_bound
