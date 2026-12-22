import SieveResidue
import SieveRemainderMean

/-! # The short-prime and remainder estimates for a single witnessed cylinder

Use the same representative in both estimates. Its main-body indicator
is paid at each exceptional short prime. Every other loss is paid once.
-/
noncomputable section
open Filter Topology
namespace TwoMarked.Mask
open Comparison Exhaust

theorem residue_inputs {m : ℕ} [NeZero m] (u : Coverage.Quad m) {q : ℕ}
    {P : ℕ → ℕ} {K : ℝ} (A : ∀ k N, Shapes q (P k) (unitFamily u N) (orbitScale K N))
    (hk : 1 ≤ K) (hp : ∀ k, 0 < P k) :
    ResidueInputs (unitFamily u) 84 P (windows q P) := by
  obtain ⟨L,hl,h⟩ := residue_bound u A hk
  refine ⟨L,fun i n => mainBody (A i n).B,hl,fun k =>
    ⟨hp k,remainder_small u A hk k,?_⟩⟩
  filter_upwards [h] with N hn
  exact ⟨fun x _ o _ => mainBody_bounds _ x o, fun p hprime _ _ => hn k p hprime⟩

end TwoMarked.Mask

#print axioms TwoMarked.Mask.residue_inputs
