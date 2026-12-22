import OrbitBasic

/-! # Integral row Gram matrices and shifts of rank at most two -/
noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.Incidence.Gram

abbrev IMat := Orbit.Mat ℤ
abbrev Row := Fin 4 → ℤ
abbrev Kbar := AlgebraicClosure ℚ

def dot (u v : Row) : ℤ := u 0 * v 3 - u 1 * v 2 - u 2 * v 1 + u 3 * v 0

def InBox (r : ℝ) (X : IMat) : Prop := ∀ i j, |(X i j : ℝ)| ≤ r

def Nice (X : IMat) : Prop :=
  dot (X 0) (X 0) ≠ 0 ∧
  dot (X 0) (X 0) * dot (X 1) (X 1) - dot (X 0) (X 1)^2 ≠ 0

def «over» (K : Type) [Field K] (X : IMat) : Orbit.Mat K :=
  X.map (algebraMap ℤ K)

def shift {K : Type} [Field K] (X : IMat) (l : K) : Orbit.Mat K :=
  «over» K X * Orbit.J * («over» K X)ᵀ - l • Orbit.J

def RankLe (n : ℕ) (X : IMat) : Prop := ∃ l : Kbar, l ≠ 0 ∧ (shift X l).rank ≤ n

def BoxCount (P : IMat → Prop) (a : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ S : Finset IMat,
    (∀ X ∈ S, InBox r X ∧ P X) → (S.card : ℝ) ≤ C * r^(a+ε)

lemma shift_entry {K : Type} [Field K] (X : IMat) (l : K) (i j : Fin 4) :
    shift X l i j = (dot (X i) (X j) : K) - l * Orbit.J i j := by
  rw [shift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ,«over», Orbit.J,dot]
  ring

lemma dot_comm (u v : Row) : dot u v = dot v u := by unfold dot; ring

lemma symmetric {K : Type} [Field K] (X : IMat) (l : K) (i j : Fin 4) :
    shift X l i j = shift X l j i := by
  rw [shift_entry,shift_entry,dot_comm]
  have h : (Orbit.J : Orbit.Mat K) i j = Orbit.J j i := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]

end TwoMarked.Incidence.Gram
