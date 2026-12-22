import IncidenceDegenerateTensor
import IncidenceDimensionTransfer

/-! # The exceptional incidence locus with vanishing bordered determinant

At a unique singular flag, vanishing of the border forces the hollow
matrix itself to be singular. This module bounds precisely that joint
locus, with arbitrary normalized singular frame. The dimension estimate
works over any characteristic-zero field, including the ultraproduct
used to deduce the uniform integral box estimate. -/

noncomputable section
open scoped Classical
namespace TwoMarked.Incidence.Geometric
open Degenerate Transference

theorem degenerate {K : Type} [Field K] [CharZero K] {B : Fin 16 → K} {v w : Frame K}
    (hv : Singular B v) (hn : Normal v w) (hd : (M B v w).det = 0) (hL : L B v w = 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range B)) ≤ 13 := by
  let a := edges B v w
  let b := extra B v w
  let z := fun i => v i 1
  let A := span ℚ a
  let F := extend A b
  let E := extend F z
  have he : ∀ i, a i ∈ E := fun i => prior F z (prior A b (gen ℚ a i))
  have hf : ∀ i, b i ∈ E := fun i => prior F z (fresh A b i)
  have hE := invert E hn (fresh F z) (coeff_mem B v w E hv he hf)
  exact (sub_degree hE).trans (thirteen a b z (by rwa [graph_edges])
    (by rw [rim_extra]; exact hL))

theorem degenerate_count (K : Type) [Field K] [CharZero K] :
    ∃ C : ℕ, ∀ r, ((cube 16 r).filter (· ∈ degenerateSet K)).card ≤ C * (r+1)^13 :=
  degenerate_count_of_trdeg K (fun hv hn hd hL => degenerate hv hn hd hL)

end TwoMarked.Incidence.Geometric

#print axioms TwoMarked.Incidence.Geometric.degenerate
#print axioms TwoMarked.Incidence.Geometric.degenerate_count
