import ProjectionJet
import BidegreeRankOne
import TransferenceEndpoint

/-! Balanced lines always lie in the finite chart. Their projections
satisfy the required congruences, in the original integral coordinates. -/

noncomputable section
namespace TwoMarked.Projection
open Orbit

variable {p : ℕ} {ℓ : Flags.Flag p} {B : Mat ℤ}

def lineVal (ℓ : Flags.Flag p) (k : Fin 4) : ℤ := ((ℓ k).getD 0).val

theorem finite_chart (hp : 1 < p) (h : Flags.Balanced ℓ) (k : Fin 4) :
    ∃ a, ℓ k = some a := by
  cases hk : ℓ k with
  | some a => exact ⟨a,rfl⟩
  | none =>
    have h₀ : (![0,1] : Fin 2 → ℤ) ≠ 0 := fun he => by
      have := congrFun he 1
      simp at this
    have h₁ := h k ![0,1] h₀ (by simp [Flags.lift, hk])
    have h₂ := Real.one_lt_rpow (by exact_mod_cast hp : 1 < (p:ℝ))
      (by norm_num : 0 < (49:ℝ)/100)
    simp at h₁
    exact (h₂.not_ge h₁).elim

theorem line_lift (hp : 1 < p) (h : Flags.Balanced ℓ) (k : Fin 4) :
    Flags.lift ℓ k = ![1,lineVal ℓ k] ∧ Flags.alt ℓ k = ![0,1] := by
  obtain ⟨a,ha⟩ := finite_chart hp h k
  simp [Flags.lift, Flags.alt, lineVal, ha]

theorem line_balanced (hp : 1 < p) (h : Flags.Balanced ℓ) (k : Fin 4) :
    Bidegree.Balanced p (lineVal ℓ k) := by
  intro r s hr hs
  have h₀ : (![r,s] : Fin 2 → ℤ) ≠ 0 := by
    intro he
    exact hr ((show r = 0 from congrFun he 0).symm ▸ dvd_zero _)
  have h₁ := h k ![r,s] h₀ (by simpa [(line_lift hp h k).1] using hs)
  change (p:ℝ)^((49:ℝ)/100) ≤ Real.sqrt ((r:ℝ)^2 + (s:ℝ)^2) at h₁
  have hh := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.le : 1 ≤ (p:ℝ))
    (by norm_num : (3:ℝ)/8 ≤ 49/100)).trans h₁
  have h₂ := pow_le_pow_left₀ (by positivity) hh 8
  rw [← Real.rpow_mul_natCast (by positivity),
    show (3:ℝ)/8*↑(8:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast,
    show (8:ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by positivity)] at h₂
  exact_mod_cast h₂

def swap {α : Type} (y : Fin 4 → α) : Fin 4 → α := ![y 0,y 2,y 1,y 3]

theorem middle_eval (B : Mat ℤ) (x : Flags.Inputs) :
    Flags.eval (pack (middle B)) x = Flags.eval (pack B) (swap x) := by
  simp [eval_pack, swap, middle, coord, hi, lo, Fin.sum_univ_four]
  ring

theorem middle_mem (h : pack B ∈ Flags.L ℓ) : pack (middle B) ∈ Flags.L (swap ℓ) := by
  have hu : swap (Flags.lift (swap ℓ)) = Flags.lift ℓ := by
    funext k
    fin_cases k <;> rfl
  have ht (i : Fin 4) : swap (Flags.tangent (swap ℓ) i) =
      Flags.tangent ℓ (![0,2,1,3] i) := by
    funext k
    fin_cases k <;> fin_cases i <;> simp [swap, Flags.tangent, Flags.lift, Flags.alt]
  obtain ⟨hv,hs⟩ := Flags.mem_L.mp h
  rw [Flags.mem_L, middle_eval, hu]
  refine ⟨hv, fun i => ?_⟩
  rw [middle_eval, ht]
  exact hs _

theorem middle_balanced (h : Flags.Balanced ℓ) : Flags.Balanced (swap ℓ) := by
  intro k
  have hu : Flags.lift (swap ℓ) k = Flags.lift ℓ (![0,2,1,3] k) := by
    fin_cases k <;> rfl
  rw [hu]
  exact h _

theorem jet_front (hp : 1 < p) (h : Flags.Balanced ℓ) (hb : pack B ∈ Flags.L ℓ) :
    Bidegree.jet p (lineVal ℓ 0) (lineVal ℓ 1) (front B) := by
  obtain ⟨hv,hs⟩ := Flags.mem_L.mp hb
  apply front_jet _ _ (lineVal ℓ 2) (lineVal ℓ 3)
  · convert hv using 2
    funext i
    fin_cases i <;> simp [(line_lift hp h _).1]
  · convert hs 0 using 2
    funext i
    fin_cases i <;> simp [Flags.tangent, (line_lift hp h _).1, (line_lift hp h _).2]
  · convert hs 1 using 2
    funext i
    fin_cases i <;> simp [Flags.tangent, (line_lift hp h _).1, (line_lift hp h _).2]
  · convert hs 2 using 2
    funext i
    fin_cases i <;> simp [Flags.tangent, (line_lift hp h _).1, (line_lift hp h _).2]
  · convert hs 3 using 2
    funext i
    fin_cases i <;> simp [Flags.tangent, (line_lift hp h _).1, (line_lift hp h _).2]

theorem jet_form (hp : 1 < p) (h : Flags.Balanced ℓ) (hb : pack B ∈ Flags.L ℓ)
    (i : Fin 2) : Bidegree.jet p (lineVal ℓ 0) (lineVal ℓ (![1,2] i)) (form i B) := by
  fin_cases i
  · exact jet_front hp h hb
  · exact jet_front hp (middle_balanced h) (middle_mem hb)

theorem front_bound {R : ℝ} (h : ∀ i j, |(B i j:ℝ)| ≤ R) (a : Bidegree.Coord) :
    |((front B a:ℤ):ℝ)| ≤ 8 * R^2 := by
  have h₀ : 0 ≤ R := (abs_nonneg _).trans (h 0 0)
  have hm (i j k l : Fin 4) : |(B i j:ℝ) * B k l| ≤ R^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (h _ _) (h _ _) (abs_nonneg _) h₀
  have hd (i : Fin 4) : |((rowDet B i:ℤ):ℝ)| ≤ 8 * R^2 := by
    simp only [rowDet, Int.cast_sub, Int.cast_mul]
    apply (abs_sub _ _).trans
    linarith only [hm i 0 i 3,hm i 1 i 2,sq_nonneg R]
  have hs (i j : Fin 4) : |((S B i j:ℤ):ℝ)| ≤ 4 * R^2 := by
    simp only [S_apply, Int.cast_add, Int.cast_sub, Int.cast_mul]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) (hm i 3 j 0)).trans
    apply (add_le_add_left (add_le_add (abs_sub _ _) (hm i 2 j 1)) _).trans
    linarith only [hm i 0 j 3,hm i 1 j 2]
  have hs' (i j : Fin 4) : |((S B i j:ℤ):ℝ)| ≤ 8 * R^2 := by
    linarith only [hs i j,sq_nonneg R]
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j
  · exact hd 0
  · exact hs' 0 1
  · exact hd 1
  · exact hs' 0 2
  · change |((S B 0 3 + S B 1 2 : ℤ):ℝ)| ≤ _
    rw [Int.cast_add]
    apply (abs_add_le _ _).trans
    linarith only [hs 0 3,hs 1 2]
  · exact hs' 1 3
  · exact hd 2
  · exact hs' 2 3
  · exact hd 3

theorem form_bound {R : ℝ} (h : ∀ i j, |(B i j:ℝ)| ≤ R) (i : Fin 2)
    (a : Bidegree.Coord) : |form i B a| ≤ (⌊8*R^2⌋₊:ℤ) := by
  have hf : ∀ j k, |((flat i B j k:ℤ):ℝ)| ≤ R := by
    intro j k
    fin_cases i
    · exact h j k
    · exact h (coord (hi j, hi k)) (coord (lo j, lo k))
  have hu : (form i B a).natAbs ≤ ⌊8*R^2⌋₊ := by
    apply Nat.le_floor
    simpa [form] using front_bound hf a
  simpa using (Int.ofNat_le.mpr hu)

end TwoMarked.Projection

#print axioms TwoMarked.Projection.jet_form
#print axioms TwoMarked.Projection.form_bound

