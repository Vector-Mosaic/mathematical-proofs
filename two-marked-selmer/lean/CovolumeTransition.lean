import CovolumeEuclidean
import JacobianChart

/-! # A chart with constant Haar density -/
noncomputable section
open Matrix Set Real UpperHalfPlane
open scoped MatrixGroups
namespace TwoMarked.Covolume

def slChart (z : Triple) : SL(2,ℝ) :=
  if hz : 1 + z 0 ≠ 0 then ⟨Jacobian.chart z, Jacobian.chart_det hz⟩ else 1

theorem chart_val {z : Triple} (h : 1 + z 0 ≠ 0) : (slChart z).val = Jacobian.chart z := by
  erw [slChart, dite_eq_left h]

theorem chart_injective : InjOn slChart {z | 0 < 1+z 0} := by
  intro u hu v hv h
  have e := congrArg Subtype.val h
  have hu' : 1 + u 0 ≠ 0 := ne_of_gt hu
  have hv' : 1 + v 0 ≠ 0 := ne_of_gt hv
  rw [chart_val hu', chart_val hv'] at e
  rw [← Jacobian.unchart_chart hu', e, Jacobian.unchart_chart hv']

def yHeight (a e : ℝ) : ℝ := (a^2 * (1+e^2))⁻¹
def xPos (a e f : ℝ) : ℝ := -(f * a⁻¹) - e * yHeight a e
def tPos (e : ℝ) : ℝ := arctan e - π/2

def transition (z : Triple) : Triple :=
  ![xPos (1+z 0) (z 1) (z 2), yHeight (1+z 0) (z 1), tPos (z 1)]

theorem yHeight_pos {a : ℝ} (ha : 0 < a) (e : ℝ) : 0 < yHeight a e := by
  unfold yHeight; positivity

theorem yHeight_sqrt {a : ℝ} (ha : 0 < a) (e : ℝ) :
    √(yHeight a e) = (a * √(1 + e^2))⁻¹ := by
  rw [yHeight, Real.sqrt_inv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]

theorem tPos_mem (e : ℝ) : tPos e ∈ Ioc (-π) (-π + 2*π) := by
  rw [tPos, Set.mem_Ioc]
  constructor <;> linarith [neg_pi_div_two_lt_arctan e, arctan_lt_pi_div_two e, pi_pos]

theorem spin_tPos (e : ℝ) :
    (spin (tPos e : Turn)).val =
      !![e / √(1+e^2), -(1 / √(1+e^2)); 1 / √(1+e^2), e / √(1+e^2)] := by
  rw [spin, rotation_matrix, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, tPos,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, sin_arctan, cos_arctan]
  simp

def rotate : SL(2,ℝ) := ⟨!![0,-1;1,0], by simp⟩

theorem triangular {a : ℝ} (ha : 0 < a) (e f : ℝ) :
    let u : ℍ := ⟨⟨xPos a e f,yHeight a e⟩,yHeight_pos ha e⟩
    (frame (u,(tPos e:Turn))).val = !![-f,-(a⁻¹+e*f);a,a*e] := by
  intro u
  change !![√u.im,u.re / √u.im;0,1 / √u.im] * (spin (tPos e : Turn)).val = _
  rw [spin_tPos]
  have hq : 0 < 1 + e^2 := by positivity
  have hp : √(1+e^2) ≠ 0 := (Real.sqrt_pos_of_pos hq).ne'
  rw [show u.re = xPos a e f from rfl, show u.im = yHeight a e from rfl,
    yHeight_sqrt ha e, xPos, yHeight]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    <;> field_simp <;> rw [Real.sq_sqrt hq.le] <;> ring

theorem rotated {z : Triple} (h : 0 < 1+z 0) :
    let u : ℍ := ⟨⟨xPos (1+z 0) (z 1) (z 2),yHeight (1+z 0) (z 1)⟩,yHeight_pos h _⟩
    rotate * slChart z = frame (u, (tPos (z 1) : Turn)) := by
  intro u
  apply Subtype.ext
  change !![(0:ℝ),-1;1,0] * (slChart z).val = _
  rw [chart_val h.ne', triangular h (z 1) (z 2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jacobian.chart, Matrix.mul_apply,Fin.sum_univ_two]

theorem transition_eq {z : Triple} (h : 0 < 1+z 0) :
    embed (frame.symm (rotate * slChart z)) = transition z := by
  rw [rotated h, frame.symm_apply_apply, embed_apply]
  have ht : angle (tPos (z 1) : Turn) = tPos (z 1) := by
    rw [angle, AddCircle.equivIoc_coe_eq (tPos_mem _)]
  rw [ht]
  rfl

theorem transition_map {z : Triple} (h : 0 < 1+z 0) :
    transition z ∈ block ⁻¹' stripRegion := by
  rw [← transition_eq h, mem_preimage, embed, block.apply_symm_apply]
  exact ⟨⟨_,rfl⟩,(AddCircle.equivIoc (2*π) (-π) (frame.symm (rotate * slChart z)).2).2⟩

theorem transition_injective : InjOn transition {z | 0 < 1+z 0} := by
  intro x hx y hy he
  rw [← transition_eq hx, ← transition_eq hy] at he
  exact chart_injective hx hy (mul_left_cancel (frame.symm.injective (embed_injective he)))

end TwoMarked.Covolume
