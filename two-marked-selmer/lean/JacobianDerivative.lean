import JacobianSection
import OrbitSection

/-!
# Strict differentiability of the invariant map

Use only finite sums and products. In particular this proof applies to real
and p-adic labels and does not require a complete algebraic closure.
-/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

abbrev V (K : Type) := Col → K
abbrev Y (K : Type) := Fin 4 → K

def pos : Col ≃ Idx := col.symm.trans row

section Field
variable {K : Type} [Field K]

def pack : Mat K ≃ₗ[K] V K where
  toFun B t := B (pos t).1 (pos t).2
  invFun z := Matrix.of fun i j => z (pos.symm (i,j))
  left_inv B := by ext i j; simp
  right_inv z := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pack_apply (B : Mat K) (t : Col) :
    pack B t = B (pos t).1 (pos t).2 := rfl

@[simp] theorem unpack_apply (x : V K) (i j : Fin 4) :
    pack.symm x i j = x (pos.symm (i,j)) := rfl

def labels (A : Data K) : Y K := ![A.1,A.2.1,A.2.2.1,A.2.2.2]

def invariant (z : V K) : Y K := labels (label (pack.symm z))

@[simp] theorem invariant_pack (B : Mat K) : invariant (pack B) = labels (label B) := by
  simp [invariant]

end Field

section Norm
variable {K : Type} [NontriviallyNormedField K]

theorem analytic_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : V K → Matrix ι ι K) (x : V K)
    (h : ∀ i j, AnalyticAt K (fun v => F v i j) x) :
    AnalyticAt K (fun v => (F v).det) x := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ (fun σ _ => ?_)
  exact (analyticAt_const).mul (Finset.analyticAt_fun_prod _ (fun i _ => h (σ i) i))

@[fun_prop] theorem analytic_eval (x : V K) (i : Col) :
    AnalyticAt K (fun v : V K => v i) x :=
  (ContinuousLinearMap.proj (R := K) (φ := fun _ : Col => K) i).analyticAt x

theorem analytic_gram (x : V K) (i j : Fin 4) :
    AnalyticAt K (fun v => gram (pack.symm v) i j) x := by
  simp only [Orbit.gram,Matrix.mul_apply,transpose_apply,unpack_apply]
  fun_prop

theorem analytic_coeff (x : V K) (k : ℕ) (hk : k ≤ 4) :
    AnalyticAt K (fun v => (gram (pack.symm v)).charpoly.coeff (4-k)) x := by
  have e (v : V K) := charpoly_coeff_eq_sum_minors (gram (pack.symm v)) k (by simpa using hk)
  simp only [Fintype.card_fin] at e
  simp only [e]
  refine (analyticAt_const).mul ?_
  refine Finset.analyticAt_fun_sum _ (fun s _ => ?_)
  exact analytic_det _ x (fun i j => analytic_gram x i.val j.val)

theorem analytic_coord (x : V K) (i : Fin 4) :
    AnalyticAt K (fun v => invariant v i) x := by
  have h₁ := analytic_coeff x 1 (by decide)
  have h₂ := analytic_coeff x 2 (by decide)
  have h₃ := analytic_coeff x 3 (by decide)
  have h₄ : AnalyticAt K (fun v => (pack.symm v).det) x :=
    analytic_det _ _ (by intro i j; exact analytic_eval _ _)
  norm_num at h₁ h₂ h₃
  fin_cases i <;> simp [invariant,labels,label,recover] <;> fun_prop

def dp (x : V K) : V K →L[K] Y K :=
  ContinuousLinearMap.pi (fun i => fderiv K (fun v => invariant v i) x)

theorem strict_dp (x : V K) : HasStrictFDerivAt invariant (dp x) x :=
  hasStrictFDerivAt_pi.mpr (fun i => (analytic_coord x i).hasStrictFDerivAt)

def projection (B : Mat K) : Matrix (Fin 4) Col K :=
  LinearMap.toMatrix' (dp (pack B)).toLinearMap

theorem proj_eval {ι : Type} (B : Mat K) (W : ι → Mat K) (i : Fin 4) (j : ι) :
    (projection B * Matrix.of (fun t k => pack (W k) t)) i j =
      dp (pack B) (pack (W j)) i := by
  exact congrFun (LinearMap.toMatrix'_mulVec (dp (pack B)).toLinearMap (pack (W j))) i

theorem deriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace K E] (x v : E) :
    HasDerivAt (fun t : K => x + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : K)).smul_const v).const_add x)

theorem deriv_invariant (B W : Mat K) :
    HasDerivAt (fun t : K => labels (label (B + t • W))) (dp (pack B) (pack W)) 0 := by
  have h := (strict_dp (pack B)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (deriv_line (K := K) (pack B) (pack W)) (by simp)
  simpa only [Function.comp_def,← map_smul,← map_add,invariant_pack] using h

end Norm
end TwoMarked.Jacobian
