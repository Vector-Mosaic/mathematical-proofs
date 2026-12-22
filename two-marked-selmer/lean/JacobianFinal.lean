import JacobianSieve
import SectionAtlasPadic

/-! # The three local applications of change of variables

For every prime the chart identities now refer directly to the tests used
in the lattice count. No sections, comparison constants or local volume
identities are required as inputs.
-/

noncomputable section
namespace TwoMarked.Comparison.Tensor
open Coverage

variable {m q : ℕ} [NeZero m] {u : Quad m}

theorem prime_charts [Fact q.Prime] (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) : PrimeCharts u q :=
  prime_charts_of SectionAtlas.padic hq hd hs

theorem unrestricted_charts (u : Quad m) : PrimeCharts u 0 :=
  unrestricted_charts_of SectionAtlas.padic u

theorem auxiliary_charts : AuxiliaryCharts :=
  auxiliary_charts_of SectionAtlas.padic

#print axioms prime_charts
#print axioms unrestricted_charts
#print axioms auxiliary_charts

end TwoMarked.Comparison.Tensor
