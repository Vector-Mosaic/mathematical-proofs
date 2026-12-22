import UpperFieldRoot
import FieldSelmerWeight
import ClassBoundPoints
import UpperExceptional

/-! # Pointwise Selmer bounds from the cubic class number estimate -/

noncomputable section
open scoped Classical NumberField
open NumberField Module IntermediateField
namespace TwoMarked.UpperBound

theorem root_weight (hc : ClassBound.Pointwise) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ x ∈ below Set.univ N, ¬ Reducible x →
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 3 →
      ∀ z : K, cubic x z = 0 →
        16 + (Selmer.order x : ℝ) ≤
          C * (N : ℝ)^ε * ((NumberField.discr K).natAbs : ℝ)^(0.2785 : ℝ) := by
  obtain ⟨A,hA,hw⟩ := FieldSelmer.label_weight hε
  obtain ⟨B,hB,hc⟩ := hc
  refine ⟨A*B,by positivity, ?_⟩
  intro N x hx hn K instF instN hd z hz
  apply (hw N x hx hn K hd z hz).trans
  apply (mul_le_mul_of_nonneg_left (hc K hd) (show 0 ≤ A*(N : ℝ)^ε by positivity)).trans
  unfold ClassBound.D
  exact le_of_eq (by ring)

theorem field_witness {x : Label} (hn : ¬ Reducible x) {P : Cubic ℤ} (hP : Presents x P) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 3 ∧
      (∃ t : K, cubic x t = 0) ∧ (NumberField.discr K).natAbs ≤ P.discr.natAbs := by
  obtain ⟨z,hz⟩ := exists_root x
  refine ⟨ℚ⟮z⟯,inferInstance,rootNumberField z,?_,?_,?_⟩
  · exact root_degree hn hz
  · exact ⟨rootElement z,rootElement_spec hz⟩
  · exact root_discr hn hP hz

theorem cubic_input_of_field_bound (hc : ClassBound.Pointwise) : CubicInput := by
  obtain ⟨C,hC,h⟩ := root_weight hc (show 0 < (0.001 : ℝ)/12 by norm_num)
  refine ⟨C,hC.le,?_⟩
  intro H _ x hx hn P hP
  obtain ⟨K,instF,instN,hK,⟨z,hz⟩,hd⟩ := field_witness hn hP
  rw [Frequency.family_eq_below] at hx
  have hu := h _ x hx hn K hK z hz
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    show (↑(12 : ℕ) : ℝ)*(0.001/12) = 0.001 by norm_num] at hu
  apply (le_add_of_nonneg_left (show (0 : ℝ) ≤ 16 by norm_num)).trans (hu.trans ?_)
  gcongr

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.cubic_input_of_field_bound
