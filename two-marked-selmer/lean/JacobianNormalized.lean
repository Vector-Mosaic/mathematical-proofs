import JacobianBall

/-! # A normalized field measure agreeing with integral coordinates -/
open MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume
variable (p : ℕ) [Fact p.Prime]

scoped instance space : MeasurableSpace ℚ_[p] := borel _
scoped instance borelSpace : BorelSpace ℚ_[p] := ⟨rfl⟩

def scalar : Measure ℚ_[p] := Measure.addHaarMeasure (unit p)
instance scalarHaar : (scalar p).IsAddHaarMeasure := by unfold scalar; infer_instance

@[simp] theorem scalar_one : scalar p (closedBall 0 1) = 1 :=
  Measure.addHaarMeasure_self (K₀ := unit p)

theorem scalar_volume (a : ℚ_[p]) (n : ℕ) :
    scalar p (closedBall a (radius p n)) = ENNReal.ofReal (radius p n) := by
  rw [volume,scalar_one,mul_one]

end TwoMarked.Jacobian.PadicVolume
