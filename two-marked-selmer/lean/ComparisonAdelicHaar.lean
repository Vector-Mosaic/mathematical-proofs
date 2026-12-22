import Mathlib

/-! Haar probability on integral p-adic tensor coordinates. -/

open MeasureTheory
noncomputable section
namespace TwoMarked.Comparison.PadicBox

variable (p : ℕ) [Fact p.Prime]

scoped instance space : MeasurableSpace ℤ_[p] := borel _
scoped instance borelSpace : BorelSpace ℤ_[p] := ⟨rfl⟩

def unit : TopologicalSpace.PositiveCompacts ℤ_[p] :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def scalar : Measure ℤ_[p] := Measure.addHaarMeasure (unit p)

instance scalarHaar : (scalar p).IsAddHaarMeasure := by unfold scalar; infer_instance
instance scalarProb : IsProbabilityMeasure (scalar p) :=
  ⟨Measure.addHaarMeasure_self (K₀ := unit p)⟩

def μ (I : Type) [Fintype I] : Measure (I → ℤ_[p]) :=
  Measure.pi fun _ : I => scalar p

variable (I : Type) [Fintype I]
instance boxHaar : (μ p I).IsAddHaarMeasure := by unfold μ; infer_instance
instance boxProb : IsProbabilityMeasure (μ p I) := by unfold μ; infer_instance

end TwoMarked.Comparison.PadicBox
