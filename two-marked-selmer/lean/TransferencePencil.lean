import TransferenceGeometry

/-! # A monic direction up to a fixed nonzero scalar -/

noncomputable section

namespace TwoMarked.Pencil

open TwoMarked.Orbit TwoMarked.QuarticGap Polynomial Finset
open scoped Classical

/-- The highest coefficient from an identity at reciprocal arguments. -/
theorem reciprocal (P Q : ℂ[X]) (d : ℕ) (hq : Q.eval 0 ≠ 0)
    (h : ∀ t : ℂ, t ≠ 0 → P.eval t = t^d * Q.eval t⁻¹) :
    P.natDegree = d ∧ P.leadingCoeff = Q.eval 0 := by
  let n := Q.natDegree
  let R := ∑ i ∈ range (n+1), C (Q.coeff i) * X^(n-i)
  have hb : R.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n i)
  have hc : R.coeff n = Q.eval 0 := by
    unfold R
    rw [finsetSum_coeff, sum_eq_single_of_mem 0 (by simp), coeff_C_mul_X_pow, Nat.sub_zero,
      ite_eq_left rfl, coeff_zero_eq_eval_zero]
    intro i hi he
    have hi' := mem_range.mp hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hb (hc ▸ hq)
  have hl : R.leadingCoeff = Q.eval 0 := by rw [leadingCoeff, hd, hc]
  have hr := leadingCoeff_ne_zero.mp (hl ▸ hq)
  have hm : P * X^n = R * X^d := by
    apply eq_of_infinite_eval_eq
    apply ((Set.finite_singleton (0:ℂ)).infinite_compl).mono
    intro t ht
    have ht' : t ≠ 0 := ht
    change (P * X^n).eval t = (R * X^d).eval t
    rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X, h t ht', mul_assoc, mul_comm (t^d)]
    congr 1
    rw [eval_eq_sum_range (p := Q), sum_mul]
    unfold R
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, pow_sub₀ _ ht' (Nat.le_of_lt_succ (mem_range.mp hi)), inv_pow]
    ring
  have hp : P ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hm
    exact mul_ne_zero hr (pow_ne_zero _ X_ne_zero) hm.symm
  constructor
  · have he := congrArg Polynomial.natDegree hm
    rw [natDegree_mul_X_pow n hp, natDegree_mul_X_pow d hr, hd] at he
    omega
  · rw [← leadingCoeff_mul_X_pow (n:=n), hm, leadingCoeff_mul_X_pow, hl]

def Δ (B : Mat ℂ) := disc (firstQuartic B)

theorem Δ_scale (t : ℂ) (B : Mat ℂ) : Δ (t • B) = t^24 * Δ B := by
  let g : Fin 4 → Orbit.Small ℂ := fun i => ![1,1,t,1] i • (1 : Orbit.Small ℂ)
  have he : transform g B = t • B := by
    unfold g
    rw [transform_smul]
    change (∏ i, ![1,1,t,1] i) • transform 1 B = _
    simp [Fin.prod_univ_four]
  let f := firstQuartic B
  let F : Q ℂ := ⟨t^4*f.a,t^4*f.b,t^4*f.c,t^4*f.d,t^4*f.e⟩
  have hf : firstQuartic (t • B) = F := by
    apply ext_eval
    intro x y
    rw [← he, firstQuartic_covariant]
    change _ = t^4*f.a*x^4 + t^4*f.b*x^3*y + t^4*f.c*x^2*y^2 + t^4*f.d*x*y^3 + t^4*f.e*y^4
    simp [g, sub₀, sub₁]
    change _ * QuarticGap.eval f x y = _
    unfold QuarticGap.eval
    ring
  rw [Δ, hf]
  change disc F = t^24 * disc f
  simp only [disc,F]
  ring

def poly (v w : Mat ℂ) : ℂ[X] :=
  disc (firstQuartic (Matrix.of fun i j => X * C (v i j) + C (w i j)))

theorem poly_eval (v w : Mat ℂ) (t : ℂ) : (poly v w).eval t = Δ (t • v + w) := by
  let M : Mat ℂ[X] := Matrix.of fun i j => X * C (v i j) + C (w i j)
  have h : (evalRingHom t).mapMatrix M = t • v + w := by ext; simp [M]; ring
  change evalRingHom t (disc (firstQuartic M)) = _
  rw [map_disc, map_firstQuartic, h]
  rfl

theorem poly_degree (v w : Mat ℂ) (hv : Δ v ≠ 0) :
    (poly v w).natDegree = 24 ∧ (poly v w).leadingCoeff = Δ v := by
  have h : (poly w v).eval 0 = Δ v := by simp [poly_eval]
  refine (reciprocal (poly v w) (poly w v) 24 (h ▸ hv) ?_).imp id (fun e => e.trans h)
  intro t ht
  rw [poly_eval, poly_eval, ← Δ_scale, smul_add, smul_inv_smul₀ ht, add_comm]


def V : Mat ℤ := B0 0 0 0 1

def toComplex (B : Mat ℤ) := (Int.castRingHom ℂ).mapMatrix B

theorem V_le (i j : Fin 4) : |V i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [V,B0]

theorem V_coord : V 0 0 = 1 := rfl

theorem V_disc : Δ (toComplex V) = 16384 := by
  have h : toComplex V = B0 (0:ℂ) 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [toComplex,V,B0]
  rw [h]
  change disc (quarticOf (B0 (0:ℂ) 0 0 1) 0) = _
  rw [disc_quarticOf (label_B0 _ _ _ _)]
  norm_num [weier, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem abs_disc (B : Mat ℤ) : ‖Δ (toComplex B)‖ = 256 * |endpointDisc B| := by
  have h : toComplex B = Complex.ofRealHom.mapMatrix (toReal B) := by
    ext i j
    simp [toComplex,toReal]
  rw [h, Δ, ← map_firstQuartic, ← map_disc]
  let d := label (toReal B)
  have hd : label (toReal B) = (d.1,d.2.1,d.2.2.1,d.2.2.2) := rfl
  change ‖((disc (quarticOf (toReal B) 0) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, disc_quarticOf hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<256)]
  rfl
end TwoMarked.Pencil

