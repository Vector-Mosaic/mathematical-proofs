import IncidenceDegenerateInvert
import IncidenceDegenerateBounds

/-! # Writing the hollow matrix and its border in the two parameter lists -/


noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

variable {K : Type} [Field K] (B : Fin 16 → K) (v w : Frame K)

def edges : Fin 6 → K :=
  ![M B v w 0 1,M B v w 0 2,M B v w 0 3,M B v w 1 2,M B v w 1 3,M B v w 2 3]

def extra : Fin 5 → K :=
  ![n B v w 0,n B v w 1,n B v w 2,n B v w 3,2 * t B v w]

theorem graph_edges : graph (edges B v w) = M B v w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graph,edges] <;> exact M_comm _ _ _ _ _

theorem rim_extra : rim (edges B v w) (extra B v w) = border B v w := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i <;>
    refine Fin.lastCases ?_ (fun l => ?_) j <;>
    simp only [border_cast_cast,border_cast_last,border_last_cast,border_last_last]
  · rfl
  · fin_cases l <;> rfl
  · fin_cases k <;> rfl
  · rw [← graph_edges]
    fin_cases k <;> fin_cases l <;> rfl

variable [CharZero K] (E : IntermediateField ℚ K)

theorem M_mem (ha : ∀ i, edges B v w i ∈ E) (i j : Fin 4) :
    M B v w i j ∈ E := by
  rw [← graph_edges]
  fin_cases i <;> fin_cases j <;>
    simp [graph,ha]

theorem n_mem (hb : ∀ i, extra B v w i ∈ E) (i : Fin 4) :
    n B v w i ∈ E := by
  fin_cases i
  · exact hb 0
  · exact hb 1
  · exact hb 2
  · exact hb 3

theorem t_mem (hb : ∀ i, extra B v w i ∈ E) :
    t B v w ∈ E := by
  have hm : 2 * t B v w ∈ E := hb 4
  have h := E.div_mem hm (show (2:K) ∈ E by rw [← one_add_one_eq_two]; exact E.add_mem E.one_mem E.one_mem)
  rwa [mul_comm,mul_div_cancel_right₀ _ (by norm_num : (2:K) ≠ 0)] at h

theorem coeff_mem (hs : Singular B v) (ha : ∀ i, edges B v w i ∈ E)
    (hb : ∀ i, extra B v w i ∈ E) (I : Finset (Fin 4)) :
    coeff B v w I ∈ E := by
  have hle : I.card ≤ 4 := by simpa using Finset.card_le_univ I
  interval_cases hc : I.card
  · rw [Finset.card_eq_zero.mp hc,coeff_empty,hs.value_eq_zero]
    exact E.zero_mem
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    rw [hs.coeff_singleton]
    exact E.zero_mem
  · have hc' : Iᶜ.card = 2 := by rw [Finset.card_compl,hc]; rfl
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hc'
    have h := M_mem B v w E ha i j
    simpa only [M,Matrix.of_apply,ite_eq_right hij,← he,compl_compl] using h
  · have hc' : Iᶜ.card = 1 := by rw [Finset.card_compl,hc]; rfl
    obtain ⟨i,he⟩ := Finset.card_eq_one.mp hc'
    simpa only [n,← he,compl_compl] using n_mem B v w E hb i
  · rw [Finset.eq_univ_of_card I (by simpa using hc),coeff_univ]
    exact t_mem B v w E hb


end Degenerate
end TwoMarked.Incidence.Geometric
