import IncidenceGramSelectMinor

/-!
# Six ruling planes and three choices of first vector

These row operations preserve the split determinant form over the
integers. Working with exact isometries leaves the shift scalar unchanged.
-/
noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.Incidence.Gram

def plane (n : Fin 6) : IMat :=
  ![!![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0],
    !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1],
    !![0,1,0,0; 0,0,0,1; -1,0,0,0; 0,0,-1,0],
    !![1,0,1,0; 0,1,0,1; 0,0,1,0; 0,0,0,1],
    !![1,1,0,0; 0,0,1,1; 0,1,0,0; 0,0,0,1]] n

def inside (n : Fin 3) : IMat :=
  ![!![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0],
    !![1,1,0,0; 0,1,0,0; 0,0,1,1; 0,0,0,1]] n

def Isometry (R : IMat) := R * Orbit.J * Rᵀ = Orbit.J

lemma plane_preserves (n : Fin 6) : Isometry (plane n) := by
  fin_cases n <;> unfold Isometry <;> decide +kernel

lemma inside_preserves (n : Fin 3) : Isometry (inside n) := by
  fin_cases n <;> unfold Isometry <;> decide +kernel

abbrev Choice := Fin 6 × Fin 3

def changeRows (c : Choice) : IMat := inside c.2 * plane c.1

theorem preserves (c : Choice) : Isometry (changeRows c) := by
  unfold changeRows Isometry
  rw [transpose_mul,mul_assoc (inside c.2) (plane c.1) Orbit.J,← mul_assoc _ (plane c.1)ᵀ,mul_assoc (inside c.2),
    show plane c.1 * Orbit.J * (plane c.1)ᵀ = Orbit.J from plane_preserves _]
  exact inside_preserves _

theorem injective {R : IMat} (h : Isometry R) : Function.Injective (fun X : IMat => R*X) := by
  have j2 : (Orbit.J : IMat) * Orbit.J = 1 := by decide +kernel
  have he : R * (Orbit.J * Rᵀ * Orbit.J) = 1 := by
    rw [←mul_assoc,←mul_assoc, show R * Orbit.J * Rᵀ = Orbit.J from h, j2]
  have hi := mul_eq_one_comm.mp he
  intro X Y hxy
  change R*X = R*Y at hxy
  have hs := congrArg (fun T => Orbit.J * Rᵀ * Orbit.J * T) hxy
  simpa only [←mul_assoc,hi,one_mul] using hs

lemma entries : ∀ c : Choice, ∀ i j, |changeRows c i j| ≤ 1 := by
  decide +kernel

theorem box {r : ℝ} {X : IMat} (hx : InBox r X) (c : Choice) :
    InBox (4*r) (changeRows c * X) := by
  intro i j
  rw [Matrix.mul_apply, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, r := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Int.cast_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast entries c i k)).trans (hx k j)
    _ = _ := by simp

variable {K : Type} [Field K]

lemma shift_change {R : IMat} (hr : Isometry R) (X : IMat) (l : K) :
    shift (R*X) l = «over» K R * shift X l * («over» K R)ᵀ := by
  have hj : «over» K Orbit.J = Orbit.J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [«over»,Orbit.J]
  have he := congrArg («over» K) hr
  have hm (A B : IMat) : «over» K (A*B) = «over» K A * «over» K B := Matrix.map_mul
  have ht (A : IMat) : «over» K Aᵀ = («over» K A)ᵀ := Matrix.transpose_map
  rw [hm,hm,hj,ht] at he
  unfold shift
  rw [hm,transpose_mul,mul_sub,sub_mul, Matrix.mul_smul, Matrix.smul_mul, he]
  simp only [mul_assoc]

lemma rank_change {R : IMat} (hr : Isometry R) (X : IMat) (l : K) :
    (shift (R*X) l).rank ≤ (shift X l).rank := by
  rw [shift_change hr]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

lemma RankLe.change {R X : IMat} {n : ℕ} (h : RankLe n X) (hr : Isometry R) :
    RankLe n (R*X) := by
  obtain ⟨l,hl,hrank⟩ := h
  exact ⟨l,hl,(rank_change hr X l).trans hrank⟩

end TwoMarked.Incidence.Gram
