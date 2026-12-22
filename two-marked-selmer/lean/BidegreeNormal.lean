import BidegreePlanes
import BidegreeRankOne

/-!
# A short integral normal to a plane

For a maximal Plücker coordinate b, the complementary 2 × 2 array
is singular modulo b. Its image is totally isotropic for the alternating
form, so orthogonality bounds its size by b, including for composite b.
Pigeonholing a square of side floor(√b)+1 now gives the normal.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

variable {b : ℕ} [NeZero b]

def turn (u : Residue (Fin 2) b) : Residue (Fin 2) b := ![u 1, -u 0]

omit [NeZero b] in
lemma turn_inj : Function.Injective (turn (b := b)) := by
  intro u v h
  funext i
  fin_cases i
  · simpa [turn] using congrFun h 1
  · simpa [turn] using congrFun h 0

theorem isotropic_card (S : Finset (Residue (Fin 2) b))
    (h : ∀ u ∈ S, ∀ v ∈ S, dot u (turn v) = 0) : S.card ≤ b := by
  have hs : ∀ y ∈ S.image turn, Complex.normSq (coeff S y) = (S.card:ℝ)^2 := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have e : coeff S (turn v) = (S.card : ℂ) := by
      unfold coeff
      calc
        _ = ∑ _ ∈ S, (1:ℂ) := sum_congr rfl fun u hu =>
          by rw [h u hu v hv, AddChar.map_zero_eq_one]
        _ = _ := by simp
    rw [e]
    simp [Complex.normSq_apply, pow_two]
  have hm : (S.card : ℝ) * (S.card : ℝ)^2 ≤ (S.card:ℝ) * (b:ℝ)^2 := by
    calc
      _ = ∑ _ ∈ S.image turn, (S.card:ℝ)^2 := by
        rw [sum_const, nsmul_eq_mul, card_image_of_injective _ turn_inj]
      _ = ∑ y ∈ S.image turn, Complex.normSq (coeff S y) :=
        (sum_congr rfl hs).symm
      _ ≤ ∑ y, Complex.normSq (coeff S y) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => Complex.normSq_nonneg _
      _ = _ := by
        have hpar := parseval S
        rw [Fintype.card_fin] at hpar
        convert hpar using 2
        congr 2
        exact Subsingleton.elim _ _
  by_cases h₀ : S.card = 0
  · simp [h₀]
  have hpos : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h₀
  have h₂ := le_of_mul_le_mul_left hm hpos
  have hh : S.card^2 ≤ b^2 := by exact_mod_cast h₂
  nlinarith

def lin2 (b : ℕ) (a c d e : ℤ) (v : ℕ × ℕ) : Residue (Fin 2) b :=
  ![↑(a*(v.1:ℤ) + c*(v.2:ℤ)), ↑(d*(v.1:ℤ) + e*(v.2:ℤ))]

omit [NeZero b] in
lemma lin2_iso (a c d e : ℤ) (h : (b:ℤ) ∣ a*e-c*d) (u v : ℕ × ℕ) :
    dot (lin2 b a c d e u) (turn (lin2 b a c d e v)) = 0 := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*e-c*d) b).mpr h
  simp [dot, Fin.sum_univ_two, lin2, turn]
  push_cast at hh
  linear_combination ((u.1:ZMod b) * v.2 - u.2 * v.1) * hh

theorem small_kernel (a c d e : ℤ) (h : (b:ℤ) ∣ a*e-c*d) :
    ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ |r| ≤ (b.sqrt:ℤ) ∧ |s| ≤ (b.sqrt:ℤ) ∧
      (b:ℤ) ∣ a*r+c*s ∧ (b:ℤ) ∣ d*r+e*s := by
  let T := range (b.sqrt+1) ×ˢ range (b.sqrt+1)
  let f := lin2 b a c d e
  have hc : (T.image f).card ≤ b := by
    apply isotropic_card
    intro u hu v hv
    obtain ⟨u',_,rfl⟩ := mem_image.mp hu
    obtain ⟨v',_,rfl⟩ := mem_image.mp hv
    exact lin2_iso a c d e h u' v'
  have ht : (T.image f).card < T.card := by
    rw [show T.card = (b.sqrt+1)*(b.sqrt+1) by simp [T]]
    exact hc.trans_lt (Nat.lt_succ_sqrt b)
  obtain ⟨u,hu,v,hv,huv,he⟩ := exists_ne_map_eq_of_card_image_lt ht
  simp only [T, mem_product, mem_range] at hu hv
  refine ⟨(u.1:ℤ)-v.1, (u.2:ℤ)-v.2, ?_, abs_le.mpr (by omega), abs_le.mpr (by omega), ?_, ?_⟩
  · by_contra! hh
    exact huv (Prod.ext (by omega) (by omega))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h₀ := congrFun he 0
    simp [f,lin2] at h₀
    push_cast
    linear_combination h₀
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h₁ := congrFun he 1
    simp [f,lin2] at h₁
    push_cast
    linear_combination h₁


abbrev Array4 := Fin 4 → Fin 4 → ℤ
abbrev Normal := Fin 4 → ℤ

def Skew (w : Array4) : Prop := ∀ i j, w i j = -w j i

def Plucker (w : Array4) : Prop :=
  ∀ i j k l, w i j * w k l = w i k * w j l - w i l * w j k

def Orth (w : Array4) (n : Normal) : Prop := ∀ i, ∑ j, w i j * n j = 0

lemma diag_zero {w : Array4} (hw : Skew w) (i : Fin 4) : w i i = 0 := by
  have := hw i i
  omega

lemma small_component {s r a c t : ℤ} (ha : |a| ≤ (b:ℤ)) (hc : |c| ≤ (b:ℤ))
    (hr : |r| ≤ (b.sqrt:ℤ)) (hs : |s| ≤ (b.sqrt:ℤ))
    (h : a*r+c*s = (b:ℤ) * t) : |t| ≤ 2*(b.sqrt:ℤ) := by
  have hb : (0:ℤ) < b := by exact_mod_cast NeZero.pos b
  apply Int.le_of_mul_le_mul_left _ hb
  calc
    _ = |a*r+c*s| := by rw [h,abs_mul,abs_of_pos hb]
    _ ≤ |a*r|+|c*s| := abs_add_le _ _
    _ ≤ (b:ℤ)*b.sqrt + (b:ℤ)*b.sqrt := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

/-- The chart whose first Plücker coordinate has maximal absolute
value b, oriented so that the coordinate is positive. -/
theorem chart_normal {w : Array4} (hw : Skew w) (hp : Plucker w)
    (hb : w 0 1 = (b:ℤ)) (hbound : ∀ i j, |w i j| ≤ (b:ℤ)) :
    ∃ n : Normal, (∃ i, n i ≠ 0) ∧ (∀ i, |n i| ≤ 2 * (b.sqrt:ℤ)) ∧ Orth w n := by
  have hdet := hp 0 1 2 3
  rw [hb] at hdet
  obtain ⟨r,s,hne,hr,hs,⟨v,hv⟩,⟨u,hu⟩⟩ :=
    small_kernel (b:=b) (w 0 2) (w 0 3) (w 1 2) (w 1 3) ⟨w 2 3, hdet.symm⟩
  have hb₁ : (b:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne b
  refine ⟨![u,-v,r,s],?_,?_,?_⟩
  · exact hne.elim (fun h => ⟨2,h⟩) (fun h => ⟨3,h⟩)
  · intro i
    fin_cases i
    · exact small_component (hbound 1 2) (hbound 1 3) hr hs hu
    · simpa using small_component (hbound 0 2) (hbound 0 3) hr hs hv
    · simpa using hr.trans (by omega : (b.sqrt:ℤ) ≤ 2*b.sqrt)
    · simpa using hs.trans (by omega : (b.sqrt:ℤ) ≤ 2*b.sqrt)
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_four, diag_zero hw, hw 1 0, hw 2 0, hw 2 1,
      hw 3 0, hw 3 1, hw 3 2, hb]
    · linarith
    · linarith
    · apply mul_left_cancel₀ hb₁
      linear_combination (w 0 2) * hu - (w 1 2) * hv + s * hdet
    · apply mul_left_cancel₀ hb₁
      linear_combination (w 0 3) * hu - (w 1 3) * hv - r * hdet

end TwoMarked.Bidegree
