import Mathlib
import TransferenceEndpoint

/-!
# Balanced flags cannot arise from a dead direction or small integral flag

A dead direction here means that the contraction vanishes modulo p at
every complementary vertex. For the separate height obstruction we give
the exact determinant loss, including its constant.
-/
namespace TwoMarked.Incidence
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ}

/-- A vertex in a complementary slice supplies the short perpendicular line. -/
theorem no_dead_pair (x : Flag p) (h : Balanced x) (i : Fin 4) (a b : ℤ)
    (hd : (p : ℤ) ∣ lift x i 0 * a + lift x i 1 * b)
    (hs : (a : ℝ)^2 + (b : ℝ)^2 < ((p : ℝ)^((49 : ℝ)/100))^2) :
    a = 0 ∧ b = 0 := by
  let v : Row := ![-b,a]
  by_contra hz
  have hv : v ≠ 0 := by
    intro e
    apply hz
    have h₀ := congrFun e 0
    have h₁ := congrFun e 1
    simp [v] at h₀ h₁
    exact ⟨h₁,h₀⟩
  have hw := h i v hv (by simpa [v] using hd)
  apply (not_lt.mpr hw)
  rw [Real.sqrt_lt (by positivity) (by positivity)]
  simpa [v,add_comm] using hs

/-- Contraction of a small tensor by a balanced direction is never the
zero polynomial unless every coefficient is zero. -/
theorem no_dead_direction (x : Flag p) (h : Balanced x) (i : Fin 4) {r : ℝ}
    (B : Vec 16) (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (hd : ∀ u : Fin 4 → Fin 2,
      (p : ℤ) ∣ lift x i 0 * B (index (Function.update u i 0)) +
                 lift x i 1 * B (index (Function.update u i 1))) :
    B = 0 := by
  ext j
  obtain ⟨u,rfl⟩ := index.surjective j
  have hsq (k : Fin 16) : (B k : ℝ)^2 ≤ r^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 2
  let f (b : Fin 2) := index (Function.update u i b)
  have hh := no_dead_pair x h i _ _ (hd u) (by
    apply lt_of_le_of_lt _ hr
    rw [two_mul]
    exact add_le_add (hsq (f 0)) (hsq (f 1)))
  have ha (b : Fin 2) : B (index (Function.update u i b)) = 0 := by
    fin_cases b
    · exact hh.1
    · exact hh.2
  simpa using ha (u i)

/-- The Euclidean length of a binary vector and height of a flag. -/
def lineNorm (v : Row) := Real.sqrt ((v 0 : ℝ)^2 + (v 1 : ℝ)^2)

def flagHeight (v : Inputs) := ∏ i, lineNorm (v i)

theorem flagHeight_ge (x : Flag p) (h : Balanced x) (v : Inputs)
    (hv : ∀ i, v i ≠ 0) (hl : ∀ i, (p : ℤ) ∣ wedge (lift x i) (v i)) :
    (p : ℝ)^((196 : ℝ)/100) ≤ flagHeight v := by
  have hh := Finset.prod_le_prod₀ (s := univ)
    (f := fun _ : Fin 4 => (p : ℝ)^((49 : ℝ)/100))
    (g := fun i => lineNorm (v i))
    (fun _ _ => by positivity) (fun i _ => h i (v i) (hv i) (hl i))
  rw [prod_const, card_univ, Fintype.card_fin,
    ← Real.rpow_mul_natCast (by positivity), show (49:ℝ)/100 * ↑(4:ℕ) = 196/100 by norm_num] at hh
  exact hh

/-- Rows and columns of the bordered matrix carry the same weights.
A determinant of integral absolute value at least one forces the total
height to be small. -/
theorem bordered_height {H R : ℝ} (hH : 0 < H) (w : Fin 5 → ℝ)
    (hw : ∏ i, w i = H^2) (Y : Matrix (Fin 5) (Fin 5) ℝ)
    (hy : ∀ i j, |Y i j| ≤ R/H) (n : ℤ) (hn : n ≠ 0)
    (hdet : (Matrix.diagonal w * Y * Matrix.diagonal w).det = (n : ℝ)) :
    H ≤ 120 * R^5 := by
  have hd : |Y.det| ≤ 120 * (R/H)^5 := by
    have hh := Matrix.det_le (A := Y) (x := R/H) (abv := AbsoluteValue.abs)
      (by exact hy)
    norm_num [Nat.factorial] at hh
    exact hh
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [← hdet,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,hw,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg H)] at h1
  have hu := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (sq_nonneg H)) (sq_nonneg H))
  field_simp at hu
  linarith

theorem exclude_balanced_height (x : Flag p) (h : Balanced x) (v : Inputs)
    (hv : ∀ i, v i ≠ 0) (hl : ∀ i, (p : ℤ) ∣ wedge (lift x i) (v i))
    (hp : 0 < p) {R : ℝ} (hs : 120 * R^5 < (p : ℝ)^((196 : ℝ)/100))
    (w : Fin 5 → ℝ) (hw : ∏ i, w i = (flagHeight v)^2)
    (Y : Matrix (Fin 5) (Fin 5) ℝ)
    (hy : ∀ i j, |Y i j| ≤ R/flagHeight v) (n : ℤ) (hn : n ≠ 0)
    (hdet : (Matrix.diagonal w * Y * Matrix.diagonal w).det = (n : ℝ)) :
    False := by
  have hlower := flagHeight_ge x h v hv hl
  have hH : 0 < flagHeight v := lt_of_lt_of_le (by positivity) hlower
  exact (not_lt.mpr (hlower.trans (bordered_height hH w hw Y hy n hn hdet))) hs

end
end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.no_dead_direction
#print axioms TwoMarked.Incidence.exclude_balanced_height

