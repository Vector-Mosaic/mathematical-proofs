import FieldTailBins

/-! # Uniform finite scales and the associated weighted first moment -/

noncomputable section
open NumberField Finset TwoMarked.ClassBound
open Filter Topology
open scoped Classical Real
namespace TwoMarked.FieldTail

def logFactor : ℝ := (2500 / Real.log 2 + 1)^5

lemma num_bins {H : ℝ} (hH : 1 ≤ H) :
    (((digit (H^5) + 1 : ℕ) : ℝ))^5 ≤ logFactor * H ^ slack := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := zero_lt_one.trans_le hH
  have hlog := Real.log_le_log (by unfold lo; positivity) (rounded (one_le_pow₀ hH (n := 5))).1
  unfold lo at hlog
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hpow := Real.log_le_rpow_div hh.le (by norm_num : (0:ℝ) < 1/500)
  have hu : (digit (H^5) : ℝ) ≤ 2500 / Real.log 2 * H ^ (1/500:ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  have he : 1 ≤ H ^ (1/500:ℝ) := Real.one_le_rpow hH (by norm_num)
  calc
    _ ≤ ((2500 / Real.log 2 + 1) * H ^ (1/500:ℝ))^5 := by
      gcongr
      push_cast
      linarith
    _ = logFactor * H ^ slack := by
      rw [mul_pow,← Real.rpow_mul_natCast hh.le (1/500:ℝ) 5]
      norm_num [logFactor,slack]

variable {K A C H : ℝ}

def Valid (K C H : ℝ) (b : Tag) : Prop :=
  (∀ j, b j ≤ digit (H^5)) ∧ volume b ≤ C * H ^ (5/2:ℝ) ∧
    ∃ s : Shape C (volume b ^ 2), Raw.Fits K b s

def indices (K C H : ℝ) (b : { b : Tag // Valid K C H b }) :
    Fin 5 → Fin (digit (H^5) + 1) := fun j => ⟨b.val j, Nat.lt_succ_of_le (b.property.1 j)⟩

theorem indices_injective : Function.Injective (indices K C H) := by
  intro x y h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

def scales (K : ℝ) (hH : 1 ≤ H) (hc : logFactor ≤ C) : Scales C H := by
  let B := { b : Tag // Valid K C H b }
  let := Fintype.ofInjective (indices K C H) indices_injective
  refine ⟨B,?_,fun b => volume b.val,?_,fun b => b.property.2.1,
    fun b => b.property.2.2.choose⟩
  · have he := Fintype.card_le_of_injective (indices K C H) indices_injective
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
    have hp := zero_lt_one.trans_le hH
    exact (show (Fintype.card B : ℝ) ≤ ((digit (H^5) + 1 : ℕ) : ℝ)^5 by exact_mod_cast he).trans
      ((num_bins hH).trans (mul_le_mul_of_nonneg_right hc (by positivity)))
  · intro b
    unfold volume hi lo
    positivity

theorem dyadic (h : RawBases) : BasisEstimate := by
  obtain ⟨K,hK,hr⟩ := h
  intro A hA
  let C := max (max logFactor (3000*K^3)) (8*K*A)
  have hc : logFactor ≤ C := (le_max_left _ _).trans (le_max_left ..)
  have hC : 3000*K^3 ≤ C := (le_max_right _ _).trans (le_max_left ..)
  have hCA : 8*K*A ≤ C := le_max_right ..
  have hk := zero_lt_one.trans_le hK
  have ha := zero_lt_one.trans_le hA
  have h8 : 8*K ≤ C := (le_mul_of_one_le_right (by positivity) hA).trans hCA
  refine ⟨C,lt_of_lt_of_le (by positivity) h8,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (K*A)] with H hH hl
  have hh := zero_lt_one.trans_le hH
  refine ⟨scales K hH hc,?_⟩
  intro k hu i
  obtain ⟨t⟩ := hr k i
  have ht : Valid K C H t.tag := by
    refine ⟨t.bounded hK hA hH hl hu,?_,t.roundedShape hK hC,t.fits_rounded hK hC⟩
    calc
      _ ≤ 8*K*√(D k.F) := t.cost
      _ ≤ 8*K*(A*H^(5/2:ℝ)) :=
        mul_le_mul_of_nonneg_left (Raw.upper hA hH hu) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hcost : volume t.tag ≤ C * D k.F ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact t.cost.trans (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _))
  obtain ⟨q⟩ := t.bounds hK ht.2.2.choose_spec
  exact ⟨⟨⟨t.tag,ht⟩,t.data,hcost,q⟩⟩

end TwoMarked.FieldTail

#print axioms TwoMarked.FieldTail.dyadic
