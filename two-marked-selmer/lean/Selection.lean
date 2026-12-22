import TransferenceBridge

/-! One bounded representative for each retained strict class. -/
noncomputable section
namespace TwoMarked.Moving
open Orbit Filter Topology
open scoped Classical

structure Selection (A : ℕ → Finset StrictPair) (C τ : ℝ) where
  kept : ℕ → Finset StrictPair
  keep : ∀ᶠ N in atTop, kept N ⊆ A N
  discard : Tendsto (fun N => (((A N \ kept N).card : ℝ) /
    (Nat.nthRoot 12 N : ℝ)^8)) atTop (𝓝 0)
  rep : ℕ → StrictPair → Mat ℤ
  unique : ∀ᶠ N in atTop, ∀ a ∈ kept N, ∀ b ∈ kept N,
    (∃ g : G ℚ, g • (Int.castRingHom ℚ).mapMatrix (rep N a) =
      (Int.castRingHom ℚ).mapMatrix (rep N b)) → a = b
  label : ∀ᶠ N in atTop, ∀ a ∈ kept N, Orbit.label ((Int.castRingHom ℚ).mapMatrix (rep N a)) =
    Orbit.dilate 4 ((a.1.1:ℚ),a.1.2.1,a.1.2.2.1,a.1.2.2.2)
  bound : ∀ᶠ N in atTop, ∀ a ∈ kept N, ∀ i j, |(rep N a i j : ℝ)| ≤ radius C τ N
  nodal : ∀ᶠ N in atTop, ∀ a ∈ kept N, ∀ p, square N a.1 p → ¬ p ∣ (model a.1).c₄.natAbs
  opposite : ∀ᶠ N in atTop, ∀ a ∈ kept N, ∀ p, square N a.1 p →
    ∃ (g : Fin 4 → Orbit.Small ℤ) (B' : Mat ℤ),
      (∀ i, |(g i).det| = p) ∧ transform g (rep N a) = (p : ℤ)^2 • B' ∧
        (∀ i j, |(B' i j : ℝ)| ≤ radius C τ N)

end TwoMarked.Moving
