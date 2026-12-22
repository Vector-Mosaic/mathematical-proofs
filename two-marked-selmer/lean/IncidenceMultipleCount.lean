import IncidenceMultiple
import IncidenceDecomposable
import IncidenceGramSelectCount

/-! # The multiple-flag exceptional set

The possible orders of the four slots are fixed independently of the
height. Each flattening is injective and preserves the coefficient box.
-/

noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset Transference
open scoped Classical

def Multiple (B : Tensor) : Prop := ∃ v w : Frame Gram.Kbar,
  Singular B v ∧ Singular B w ∧ ¬ Same v w

private theorem flat_box {B : Tensor} {r : ℝ} (hr : 1 ≤ r)
    (h : B ∈ cube 16 ⌊r⌋₊) (π : Equiv.Perm (Fin 4)) : Gram.InBox r (flat π B) := by
  intro i j
  apply le_trans _ (Nat.floor_le (show 0 ≤ r by linarith))
  exact_mod_cast flat_bound π h i j

private def exceptional (π : Equiv.Perm (Fin 4)) (r : ℝ) : Finset Tensor :=
  (cube 16 ⌊r⌋₊).filter fun B =>
    Decomposable Gram.Kbar (flat π B) ∨ Gram.RankLe 2 (flat π B)

private theorem covering (r : ℝ) :
    ((cube 16 ⌊r⌋₊).filter Multiple).card ≤
      ∑ π : Equiv.Perm (Fin 4), (exceptional π r).card := by
  refine le_trans ?_ (card_biUnion_le (t := fun π => exceptional π r))
  apply card_le_card
  intro B hb
  obtain ⟨hh,v,w,hv,hw,hne⟩ := mem_filter.mp hb
  obtain ⟨π,hπ⟩ := multiple hv hw hne
  exact mem_biUnion.mpr ⟨π,mem_univ _,mem_filter.mpr ⟨hh,hπ⟩⟩

private theorem box_of_integer {P : Gram.IMat → Prop} (d : ℕ)
    (hd : ∀ {n : ℕ}, 1 ≤ n → ∀ S : Finset Gram.IMat,
        (∀ A ∈ S, (∀ i j, |A i j| ≤ (n:ℤ)) ∧ P A) →
        S.card ≤ d * n ^ 13) :
    Gram.BoxCount P 13 := by
  intro ε hε
  refine ⟨(d:ℝ) + 1,by positivity,?_⟩
  intro r hr S hs
  have hr₀ : 0 ≤ r := by linarith
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have h₁ := hd hn S (by
    intro A ha
    obtain ⟨hb,h⟩ := hs A ha
    refine ⟨fun i j => ?_,h⟩
    rw [Int.natCast_floor_eq_floor hr₀,Int.le_floor]
    exact_mod_cast hb i j)
  calc
    (S.card : ℝ) ≤ (d : ℝ) * (⌊r⌋₊ : ℝ)^13 := by exact_mod_cast h₁
    _ ≤ ((d:ℝ)+1) * r^13 := by
      gcongr
      · linarith
      · exact Nat.floor_le hr₀
    _ ≤ _ := by
      rw [Real.rpow_add (show 0 < r by linarith)]
      norm_num
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hr hε.le)) (by positivity)

theorem multiple_count (h : Gram.BoxCount (Gram.RankLe 2) 13) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      (((cube 16 ⌊r⌋₊).filter Multiple).card : ℝ) ≤ C * r^13 * r^((1:ℝ)/35976) := by
  have hd : Gram.BoxCount (Decomposable Gram.Kbar) 13 :=
    box_of_integer decomposableConstant (decomposable_count (K := Gram.Kbar))
  obtain ⟨C,hC,hf⟩ := Gram.BoxCount.union hd h (show (0:ℝ) < 1 / 35976 by norm_num)
  refine ⟨(Fintype.card (Equiv.Perm (Fin 4)) : ℝ) * C, by positivity,?_⟩
  intro r hr
  have hpos : 0 < r := by linarith
  have hπ (π : Equiv.Perm (Fin 4)) :
      ((exceptional π r).card : ℝ) ≤ C * r^(13 + (1:ℝ)/35976) := by
    rw [← card_image_of_injective _ (flat_injective π)]
    apply hf r hr
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb,h'⟩ := mem_filter.mp hb
    exact ⟨flat_box hr hb π,h'⟩
  calc
    _ ≤ ∑ π : Equiv.Perm (Fin 4), ((exceptional π r).card : ℝ) := by
      exact_mod_cast covering r
    _ ≤ ∑ _π : Equiv.Perm (Fin 4), C * r^(13 + (1:ℝ)/35976) :=
      sum_le_sum fun π _ => hπ π
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Real.rpow_add hpos]
      norm_num
      ring

end TwoMarked.Incidence.Geometric
