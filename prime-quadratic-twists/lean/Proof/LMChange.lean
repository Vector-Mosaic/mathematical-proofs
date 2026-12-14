import MPOuter

/-!
# Raising the level in the regularized Dirichlet function

Only the primes in the quotient of the two levels can contribute a
nontrivial local factor. Thus on Re s ≥ −2 the cost of changing level
from m to q is bounded by (q/m)³, uniformly even at s = 1.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter DirichletCharacter Finset
open scoped Classical Topology Real

variable {m q : ℕ} [NeZero m] [NeZero q] (χ : DirichletCharacter ℂ m)

theorem norm_regL_changeLevel (hm : m ∣ q) {s : ℂ} (hs : -2 ≤ s.re) :
    ‖regL (changeLevel hm χ) s‖ ≤ ‖regL χ s‖ * ((q / m : ℕ) : ℝ) ^ 3 := by
  obtain ⟨d, rfl⟩ := hm
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => NeZero.ne (m*d) (by rw [h, mul_zero])
  have : NeZero d := ⟨hd.ne'⟩
  rw [← regL_mul_trim χ (r := d), norm_mul, Nat.mul_div_cancel_left _ (NeZero.pos m)]
  exact mul_le_mul_of_nonneg_left
    (norm_trim_le χ hd (n := 2) (by norm_num; exact hs)) (norm_nonneg _)

#print axioms norm_regL_changeLevel

end PrimeTwists.Moment
