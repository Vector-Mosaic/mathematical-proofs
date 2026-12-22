import Exhaust

/-!
# The four prime ranges in one height convention

N is the height as an integer, not its twelfth root. The comparisons
p^12000 ≤ N^1499, p^50 ≤ N^9 and p^24 ≤ N^7 encode the three boundaries
H^1.499, H^2.16 and H^3.5 exactly. No logarithm, rounding or disjoint
dyadic endpoint convention enters this partition.
-/

noncomputable section
open Filter Topology Finset TwoMarked.Exhaust
open scoped Classical
namespace TwoMarked.Moving

def square (N : ℕ) (x : Label) (p : ℕ) : Prop :=
  p.Prime ∧ N < p^84 ∧ p^2 ∣ (model x).Δ.natAbs

def short (N : ℕ) (x : Label) : Prop :=
  ∃ p, square N x p ∧ (p^12000 ≤ N^1499 ∨ p ∣ (model x).c₄.natAbs)

def middle (N : ℕ) (x : Label) : Prop :=
  ∃ p, square N x p ∧ ¬ p ∣ (model x).c₄.natAbs ∧ N^1499 < p^12000 ∧ p^50 ≤ N^9

def marked (N : ℕ) (x : Label) : Prop :=
  ∃ p, square N x p ∧ ¬ p ∣ (model x).c₄.natAbs ∧ N^9 < p^50 ∧ p^24 ≤ N^7

def field (N : ℕ) (x : Label) : Prop :=
  ∃ p, square N x p ∧ ¬ p ∣ (model x).c₄.natAbs ∧ N^7 < p^24

abbrev weight (x : Label) : ℝ := 16 + (Selmer.order x : ℝ)

def total (B : ℕ → Finset Label) (f : Label → ℝ)
    (E : ℕ → Label → Prop) (N : ℕ) : ℝ :=
  ∑ x ∈ (B N).filter (E N), f x

def negligible (B : ℕ → Finset Label) (f : Label → ℝ)
    (E : ℕ → Label → Prop) : Prop :=
  Tendsto (fun N => total B f E N / (Nat.nthRoot 12 N : ℝ)^8) atTop (𝓝 0)

end TwoMarked.Moving
