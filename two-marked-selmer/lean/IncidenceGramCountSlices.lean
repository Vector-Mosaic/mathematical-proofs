import IncidenceGramCountSection
import IncidenceGramCountRadical
import IncidenceGramSchur

/-!
# Counting the Schur-complement slices

There are at most two cleared pairs (l,m) for fixed first three rows.
The frame and its choice of fixed coordinate can depend on that pair.
-/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur
open Finset
open scoped Classical

def weight (R : ℕ) := 10^9 * (R:ℤ)^18

variable {R : ℕ} {u v w : Row} {lm : ℤ × ℤ} {L : ℝ}

theorem weight_ge (hR : 1 ≤ R) : (R:ℤ) ≤ weight R := by
  have hr : 1 ≤ (R:ℤ) := by exact_mod_cast hR
  calc
    _ ≤ (R:ℤ)^18 := by simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ 18)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by decide)

theorem frame_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (ht : lm ∈ pairs u v w) (ha : dot u u ≠ 0) (hd : delta u v ≠ 0) (hl : lm.1 ≠ 0) :
    (frame u v w lm.1 lm.2 ha hd hl).Bounded (weight R) := by
  have hr : (1:ℤ) ≤ R := by exact_mod_cast hR
  have he (i) : Bounded R (Frame.e i) := by
    intro j
    rw [Frame.e_apply]
    split <;> simp
    omega
  exact ⟨hr.trans (weight_ge hR), fun i => (hu i).trans (weight_ge hR),
    fun i => C_bound hR hu hv hw ht (he i), fun i j => D_bound hR hu hv (he i) (he j),
    fun i => E_bound hR hu hv hw ht (he i), E_bound hR hu hv hw ht hu,
    target_bound hR hu hv hw ht, offset_bound hR hu hv hw ht⟩

def pairSolution (u v w : Row) (lm : ℤ × ℤ) (z : Row) :=
  lm.1 ≠ 0 ∧ C u v w lm.1 z = target u v w lm.1 lm.2 ∧
  D u v z z + E u v lm.1 z + offset u v lm.2 = 0

theorem last_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (ha : dot u u ≠ 0) (hd : delta u v ≠ 0) (hc : ConicCost (weight R) L) (hL : 0 < L)
    (S : Finset Row)
    (hs : ∀ z ∈ S, Bounded R z ∧ ∃ b ∈ pairs u v w, pairSolution u v w b z) :
    (S.card:ℝ) ≤ 2*((4+L)*(2*(R:ℝ)+1)) := by
  let T (b : ℤ × ℤ) := S.filter (pairSolution u v w b)
  have hg (b : ℤ × ℤ) (hb : b ∈ pairs u v w) :
      ((T b).card:ℝ) ≤ (4+L)*(2*(R:ℝ)+1) := by
    by_cases hn : (T b).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨x,hx⟩ := hn
    have hl := (mem_filter.mp hx).2.1
    let A := frame u v w b.1 b.2 ha hd hl
    obtain ⟨s⟩ := A.exists_chart
    refine s.count (frame_bound hR hu hv hw hb ha hd hl) hc hL (weight_ge hR) (T b) ?_
    intro z hz
    exact ⟨(mem_filter.mp hz).2.2, (hs z (mem_filter.mp hz).1).1⟩
  have ht : S ⊆ (pairs u v w).biUnion T := by
    intro z hz
    obtain ⟨_,b,hb,he⟩ := hs z hz
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hz,he⟩⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card ht).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  refine (h.trans (sum_le_sum hg)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairs_card u v w) (by positivity)

end TwoMarked.Incidence.Gram.Schur

