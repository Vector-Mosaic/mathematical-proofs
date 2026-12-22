import FieldTailClasses

/-! # Geometric input before rounding or shearing -/

noncomputable section
open NumberField TwoMarked.ClassBound
open scoped Classical Real
namespace TwoMarked.FieldTail

structure Raw (K : ℝ) (k : Cubic) (i : TwoClasses k.F) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  ha : 1 ≤ a
  hab : a ≤ b
  hc : 1 ≤ c
  hcd : c ≤ d
  hde : d ≤ e
  h1 : √(D k.F) ≤ a*b
  h2 : a*b ≤ K * √(D k.F)
  h3 : √(D k.F) ≤ c*d*e
  h4 : c*d*e ≤ K * √(D k.F)
  data : IdealData i
  snd : ∃ x, (data.p.p x).2 ≠ 0
  μ : k.F → ℝ
  nonneg : ∀ x, 0 ≤ μ x
  tri : ∀ x y, μ (x+y) ≤ μ x + μ y
  scale : ∀ (n : ℕ) x, μ (n • x) ≤ n * μ x
  lengths : ∀ j, μ (data.b j) ≤ side c d e j
  integral : ∀ x ∈ data.frame.lattice, ∀ y ∈ data.frame.lattice,
    ∃ m n : ℤ, data.p.p (x*y) = ((m:ℚ),(n:ℚ))
  estimate : ∀ x y,
    |((data.p.p (x*y)).1:ℝ)| ≤ K * μ x * μ y / a ∧
    |((data.p.p (x*y)).2:ℝ)| ≤ K * μ x * μ y / b

def RawBases : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ (k : Cubic) (i : TwoClasses k.F), Nonempty (Raw K k i)

end TwoMarked.FieldTail
