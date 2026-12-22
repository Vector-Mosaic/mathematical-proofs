import ComparisonAdelicOrbit
import JacobianFinal
import RealUnfold

/-! # The finite-prime sieve on the full family and on a witnessed cylinder

These results use the actual family, real orbit weights and finite-place
conditions. All local and archimedean masses are theorems here.
-/

noncomputable section
open Filter Topology
namespace TwoMarked.Comparison.Tensor
open Coverage Exhaust

theorem unrestricted_counts :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Monotone k ∧ ∀ P : ℕ, 3 ≤ P →
      FixedCounts (mainTotal (tests (0 : Quad 1) 0) (latticeWeights (0 : Quad 1) k) P)
        (4 * volume P) :=
  lattice_upper RealUnfold.mass_limit (unrestricted_charts _)

variable {m q : ℕ} (u : Quad m) [NeZero m] [Fact q.Prime]

theorem mask_counts (hw : Witnessed u) (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) {P : ℕ → ℕ} (hm : ∀ j, m ≤ P j) :
    ∀ j, WitnessInputs (P j) (finiteMean (unitFamily u) P (Mask.windows q P) j) :=
  fun j => strict_witness u hw hq hd hs (hm j) RealUnfold.mass_limit
    (prime_charts hq hd hs) auxiliary_charts

/-- Fixed cutoff first, then removal of the cut. The inner limit is
    the actual mean of the finite-prime weighted integral orbit count. -/
theorem strict_limit (hw : Witnessed u) (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) {P : ℕ} (hm : m ≤ P) :
    Tendsto (fun N => avg (unitFamily u N) (fun x => (Mask.W q P x).retained P))
      atTop (𝓝 (volume P)) :=
  (mask_counts u hw hq hd hs (P := fun _ => P) (fun _ => hm) 0).tendsto

#print axioms unrestricted_counts
#print axioms mask_counts
#print axioms strict_limit

end TwoMarked.Comparison.Tensor
