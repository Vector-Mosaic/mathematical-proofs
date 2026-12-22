import ComparisonAdelicTheorem
import Synthesis
import SieveResidueInputs

/-! # The witnessed lower sieve

Choose one split prime and retain the classes strict at that prime.
No cutoff depends on the label height. The local masses and estimates
for short exceptional primes apply to the very same orbits.
-/
noncomputable section
open Filter Topology Finset
namespace TwoMarked.Mask
open Coverage Glue Comparison Exhaust

theorem lower_inputs (m : ℕ) [NeZero m] (u : Quad m) (hu : Witnessed u) :
    Nonempty (StrictSieve IntegralOrbit RationalOrbit u) := by
  have hw := hu
  obtain ⟨q,_,hp,_,hq,_,_,hd,_,hs,_⟩ := hw
  let _ : Fact q.Prime := ⟨hp⟩
  rw [testA,dite_eq_left hp] at hs
  let P := fun j : ℕ => j + m + 17
  have hm (j) : m ≤ P j := by unfold P; omega
  have hP (j) : 17 ≤ P j := by unfold P; omega
  refine ⟨⟨P, windows q P, tendsto_atTop_mono
    (show ∀ j : ℕ, j ≤ P j from fun j => by unfold P; omega) tendsto_id,
    fun j => Eventually.of_forall fun N x hx => strict_sound hu (hP j) hx,
    fun j => Eventually.of_forall fun N x hx => ?_,
    Tensor.mask_counts u hu hq hd hs hm,
    residue_inputs u (fun j N => shapes q (P j) N (cut {u})) one_constant
      (fun j => lt_of_lt_of_le (by decide) (hP j))⟩⟩
  have he := (mem_below.mp hx).1
  change red m x ∈ ({u} : Finset (Quad m)) at he
  rw [← mem_singleton.mp he, show project q (red m x) = red q x from
    project_int hd _ _ _ _] at hs
  exact strict_size hq hs (eligible hu hx)

#print axioms lower_inputs

end TwoMarked.Mask
