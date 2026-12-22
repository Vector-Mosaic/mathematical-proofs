import RealCountReduction
import RealCountCusp
import RealCountOrbitWeight

/-! # Removing the expanding orbit window -/
open Finset Filter Topology
open scoped Matrix.Norms.Elementwise Classical
noncomputable section
namespace TwoMarked.RealCount
open Orbit Glue

variable {R K : ℝ} {X : Type} {S : Finset X} {j : X → Shape} {B : X → Mat ℤ}

def missed (R : ℝ) (n : ℕ) (S : Finset X) (o : X → IntegralOrbit) : Finset X :=
  S.filter (fun x => ¬ (members R n (o x)).Nonempty)

theorem not_missed (hR : 0 < R) (n : ℕ) {x : X} (o : X → IntegralOrbit)
    {M : Mat ℤ} (he : integralOrbit M = o x) (hu : normalize R M ∈ unitTensors)
    (h : ∀ i j, |(M i j : ℝ)| ≤ n * R) :
    (members R n (o x)).Nonempty := by
  refine ⟨point M, (mem_members hR).mpr ⟨he,hu,?_⟩⟩
  rw [tensor_point,normalize,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR,
    inv_mul_le_iff₀ hR,mul_comm]
  exact (Matrix.norm_le_iff (by positivity)).mpr (fun i j => by
    rw [Real.norm_eq_abs]
    exact h i j)

def missCost (K R : ℝ) (n : ℕ) :=
  3^16 * (16*(K*R))^16 / ((n:ℝ)/K) * 16 + cuspCost (K*R)

theorem missed_bound (hR : 0 < R) (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (o : X → IntegralOrbit) (F : ReducedFamily S j B (K*R))
    (hr : ∀ x ∈ S, NoFirstRoot (B x))
    (he : ∀ x ∈ S, integralOrbit (B x) = o x)
    (hu : ∀ x ∈ S, normalize R (B x) ∈ unitTensors) :
    ((missed R n S o).card : ℝ) ≤ missCost K R n := by
  let T := missed R n S o
  let p := fun x => coef (B x) ∅ ≠ 0
  let M := T.filter p
  let U := T.filter (fun x => ¬p x)
  have ht : T ⊆ S := filter_subset _ _
  have hm : M ⊆ T := filter_subset _ _
  have hU : U ⊆ S := (filter_subset _ _).trans ht
  have hs := hm.trans ht
  have hc : (T.card : ℝ) = (M.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not p (s := T)).symm
  rw [show missed R n S o = T from rfl,hc,missCost]
  apply add_le_add
  · apply (F.restrict hs).main_tail (fun x hx => (mem_filter.mp hx).2) (by positivity)
    intro x hx
    by_contra! h
    have hu' : K*R * D (j x) ≤ (n:ℝ)*R := by
      have hl := (lt_div_iff₀ hK).mp h
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hl.le hR.le
    exact (mem_filter.mp (hm hx)).2 (not_missed hR n o (he x (hs hx)) (hu x (hs hx))
      (fun i r => (in_box (mul_pos hK hR) (F.bound x (hs hx)) i r).trans hu'))
  · exact (F.restrict hU).cusp_upper (fun x hx => not_not.mp (mem_filter.mp hx).2)
      (fun x hx => hr x (hU hx))


theorem tendsto_missCost {R : ℕ → ℝ} {n : ℕ → ℕ} (hK : 0 < K)
    (hR : Tendsto R atTop atTop) (hn : Tendsto n atTop atTop) :
    Tendsto (fun N => missCost K (R N) (n N) / R N ^ 16) atTop (𝓝 0) := by
  have hc := (tendsto_cusp.comp (hR.const_mul_atTop hK)).mul_const (K^16)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hm := (tendsto_const_nhds (x := 3^16 * (16*K)^16 * K * 16)).div_atTop ht
  rw [zero_mul] at hc
  have hs := hm.add hc
  rw [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0),hn.eventually (eventually_gt_atTop 0)]
    with N hp hn'
  simp only [Function.comp_apply,missCost]
  field_simp

end TwoMarked.RealCount


