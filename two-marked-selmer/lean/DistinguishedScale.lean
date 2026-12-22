import DistinguishedTensor

open Matrix Finset
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 900000

variable {p : ℕ} {a b r s h : ℤ} {R ρ : ℝ}

def AtMost (X : TMat) (L : ℝ) := ∀ i j, |X i j| ≤ L

lemma Height.initial (hh : Height a b r s h R) :
    AtMost (act (gauge (R^2)) (gauge R) (gauge R) (gauge R) (rawTensor a b r s h)) R := by
  have hR := zero_lt_one.trans_le hh.r_one
  rw [diagonal]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rawTensor,abs_mul,abs_inv,abs_pow,abs_of_pos hR,hR.le] <;>
    field_simp <;> first | exact hh.a_bound | exact hh.b_bound | exact hh.r_bound | exact hh.s_bound | exact hh.h_bound | exact le_rfl

lemma AtMost.mul {A B : TMat} {L K : ℝ} (ha : AtMost A L) (hb : AtMost B K) :
    AtMost (A * B) (4*L*K) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin 4, L*K := by
      refine sum_le_sum (fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
    _ = 4*L*K := by simp; ring

lemma AtMost.pair {A B : Plane} {L : ℝ}
    (ha : ∀ i j, |A i j| ≤ L) (hb : ∀ i j, |B i j| ≤ L) :
    AtMost (Orbit.pair A B) (L*L) := by
  intro i j
  simp only [Orbit.pair,Matrix.of_apply,abs_mul]
  exact mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (ha 0 0))

def C : ℝ := 16*144^4
theorem C_one : 1 ≤ C := by norm_num [C]

theorem AtMost.reduced {A B D E : Plane} {T : TMat} (ht : AtMost T R)
    (ha : ∀ i j, |A i j| ≤ 144) (hb : ∀ i j, |B i j| ≤ 144)
    (hd : ∀ i j, |D i j| ≤ 144) (he : ∀ i j, |E i j| ≤ 144) :
    AtMost (act A B D E T) (C*R) := by
  have hx : AtMost (Orbit.pair D E)ᵀ (144*144) := fun i j => AtMost.pair hd he j i
  rw [show C*R = 4*(4*(144*144)*R)*(144*144) by unfold C; ring]
  exact ((AtMost.pair ha hb).mul ht).mul hx

theorem change_cancel {d : ℝ} (hd : 0 < d) (v : ℤ) :
    change ρ d v * gauge d = gauge ρ * shear v := by
  have he : gauge d⁻¹ * gauge d = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gauge,Matrix.mul_apply,hd.ne']
  unfold change
  rw [Matrix.mul_assoc,he,Matrix.mul_one]

lemma Chart.initial (t : Chart p a b r s h) (hh : Height a b r s h R)
    (hρ : 0 < ρ) (hp : ρ^2=p) :
    castTensor t.tensor =
      act (change ρ (R^2) t.u) (change ρ R t.v) (change ρ R t.w) (change ρ R t.j)
        (act (gauge (R^2)) (gauge R) (gauge R) (gauge R) (rawTensor a b r s h)) := by
  have hr := zero_lt_one.trans_le hh.r_one
  rw [t.tensor_eq hρ hp,act_mul,act_mul,change_cancel (sq_pos_of_pos hr),change_cancel hr,
    change_cancel hr,change_cancel hr]

end TwoMarked.Distinguished
