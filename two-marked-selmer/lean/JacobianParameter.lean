import JacobianChartDerivative

/-!
# Coordinates on a branch

The source splits into four copies of SL₂ near the identity, then the
four label coordinates. The last four variables may be passed through
any analytic local section.
-/
open Matrix Filter Topology
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

section Field
variable {K : Type} [Field K]

def z (v : V K) (i : Fin 4) (j : Fin 3) : K := v (.inl (j,i))
def y (v : V K) (j : Fin 4) : K := v (.inr j)
def group (v : V K) (i : Fin 4) : Orbit.Small K := chart (z v i)
def Valid (v : V K) : Prop := ∀ i, 1 + z v i 0 ≠ 0

theorem group_factor {v : V K} (h : Valid v) : factor (group v) = 1 := by
  simp [factor,group,fun i => chart_det (h i)]

def parameter (σ : Y K → V K) (v : V K) : V K :=
  pack (transform (group v) (pack.symm (σ (y v))))

def shift {ι : Type} [DecidableEq ι] (v : ι → K) (k : ι) (t : K) := v + t • Pi.single k 1

theorem shift_y (v : V K) (j : Lie) (t : K) : y (shift v (.inl j) t) = y v := by
  ext i
  simp [y,shift]

theorem shift_z (v : V K) (j : Fin 4) (t : K) :
    group (shift v (.inr j) t) = group v := by
  have e : z (shift v (.inr j) t) = z v := by
    ext i k
    simp [z,shift]
  unfold group
  rw [e]

theorem shift_coord (v : V K) (j : Fin 4) (t : K) :
    y (shift v (.inr j) t) = shift (y v) j t := by
  ext i
  simp [y,shift,Pi.single_apply]

theorem shift_slot (v : V K) (i : Fin 4) (j : Fin 3) (t : K) :
    group (shift v (.inl (j,i)) t) =
      Function.update (group v) i (chart (shift (z v i) j t)) := by
  ext k : 1
  by_cases h : k = i
  · subst k
    rw [Function.update_self]
    unfold group
    congr 1
    ext m
    simp [z,shift,Pi.single_apply]
  · rw [Function.update_of_ne h]
    unfold group
    congr 1
    ext m
    simp [z,shift,h]

def frame4 (v : V K) : Matrix Col Col K :=
  fromBlocks (blockDiagonal (fun i => frame (z v i))) 0 0 1

theorem frame4_det {v : V K} (h : Valid v) : (frame4 v).det = 1 := by
  rw [frame4,det_fromBlocks_zero₁₂,det_blockDiagonal,det_one]
  simp [fun i => frame_det (h i)]

theorem frame4_left (v : V K) (B : Mat K) (W : Fin 4 → Mat K) (i : Fin 4) (j : Fin 3)
    (t : Col) :
    (square B W * frame4 v) t (.inl (j,i)) = pack (slot B i (column (z v i) j)) t := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  have e : slot B i (column (z v i) j) =
      ∑ k, frame (z v i) k j • slot B i (gen k) := by
    change slotMap B i (∑ k, frame (z v i) k j • gen k) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  simp [square,frame4,raw,direction,Fintype.sum_prod_type,blockDiagonal_apply,
    e,Matrix.sum_apply,mul_comm,pos]

theorem frame4_right (v : V K) (B : Mat K) (W : Fin 4 → Mat K) (i : Fin 4)
    (t : Col) :
    (square B W * frame4 v) t (.inr i) = pack (W i) t := by
  simp [square,frame4,raw,direction,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,pos]

end Field

section Analytic
variable {K : Type} [NontriviallyNormedField K]
theorem analytic_y (v : V K) : AnalyticAt K y v :=
  AnalyticAt.pi (fun j => analytic_eval v (.inr j))

theorem analytic_group {v : V K} (hv : Valid v) (i : Fin 4) (r s : Fin 2) :
    AnalyticAt K (fun x => group x i r s) v := by
  have h : 1 + v (.inl (0,i)) ≠ 0 := hv i
  fin_cases r <;> fin_cases s <;>
    simp [group,chart,z] <;> fun_prop (disch := exact h)

theorem analytic_parameter (σ : Y K → V K) {v : V K} (hv : Valid v)
    (hσ : AnalyticAt K σ (y v)) : AnalyticAt K (parameter σ) v := by
  have a := analyticAt_pi_iff.mp (hσ.comp (analytic_y v))
  have h := analytic_group hv
  refine AnalyticAt.pi (f := fun i x => parameter σ x i) (fun i => ?_)
  simp only [parameter,pack_apply,transform,Matrix.mul_apply,unpack_apply,pair,
    Matrix.transpose_apply,Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ (fun j _ => ?_)
  refine AnalyticAt.fun_mul ?_ ((h _ _ _).fun_mul (h _ _ _))
  refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
  exact ((h _ _ _).fun_mul (h _ _ _)).fun_mul (a (pos.symm (k,j)))

end Analytic
end TwoMarked.Jacobian
