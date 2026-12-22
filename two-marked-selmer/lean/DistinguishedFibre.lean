import DistinguishedRotate

open Finset
open scoped Classical
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 1000000
variable {q : Shape} {R h₀ : ℝ}

def cost (q : Shape) (R h₀ : ℝ) :=
  (9*(top h₀)^2 * (sliceConstant loss * (wide R h₀)^4 * (q.s*q.t*q.r) /
    max q.s (max q.t q.r))) * ∏ e, (1+2*(width R q.s q.t q.r e)/base h₀)

lemma top_one (hh : 288 < h₀) : 1 ≤ top h₀ := by unfold top; linarith
lemma slice_pos : 0 < sliceConstant loss := by
  have := loss_pos
  unfold sliceConstant
  positivity

lemma widths_nonneg (q : Shape) (hr : 1 ≤ R) (e : Index) :
    0 ≤ width R q.s q.t q.r e :=
  (width_pos (zero_lt_one.trans_le hr) (dy_pos _) (dy_pos _) (dy_pos _) _).le

theorem cost_nonneg (q : Shape) (hr : 1 ≤ R) (hh : 288 < h₀) : 0 ≤ cost q R h₀ := by
  have hu := base_pos hh
  have hs : 0 < q.s := dy_pos _
  have ht : 0 < q.t := dy_pos _
  have hv : 0 < q.r := dy_pos _
  have := slice_pos
  unfold cost
  refine mul_nonneg (by positivity) (prod_nonneg fun e _ => ?_)
  have := widths_nonneg q hr e
  positivity

theorem cost_bound (S : Finset Record) (hr : 1 ≤ R) (hh : 288 < h₀)
    (hq : q.Compatible R h₀) (h : ∀ z ∈ S, ∃ e, q.mark R h₀ e z) :
    (S.card:ℝ) ≤ 8*cost q R h₀ := by
  choose! f hf using h
  have himg : ((S.image f).card:ℝ) ≤ 8 := by
    have hl := card_le_univ (S.image f)
    rw [show Fintype.card Index = 8 by decide] at hl
    exact_mod_cast hl
  apply byImage S f (cost_nonneg q hr hh) himg
  intro e _
  have hc : 1 ≤ q.c := dy_one _
  have h₁ : 1 ≤ top h₀*q.c := one_le_mul_of_one_le_of_one_le (top_one hh) hc
  have h₂ : 1 ≤ top h₀/q.c := (one_le_div (zero_lt_one.trans_le hc)).mpr hq.1
  refine record_count _ (i:=e.1) (j:=e.2.1) (k:=e.2.2) hq.2.2.2.2 (dy_pos _) (base_pos hh)
    h₁ h₂ (widths_nonneg q hr) ?_
  intro z hz
  obtain ⟨hz',e'⟩ := mem_filter.mp hz
  subst e
  exact hf _ hz'

theorem fibre_mass (S : Finset Label) (hr : 1 ≤ R) (hh : 288 < h₀) (i : Fin 3)
    (hq : q.Compatible R h₀)
    (h : ∀ l ∈ S, many q R h₀ (rotate i l)) :
    (S.card:ℝ)*q.mass ≤ 8*cost q R h₀ := by
  choose! f hsize hf using fun l hl => (h l hl).2
  have hd : (↑S : Set Label).PairwiseDisjoint f := by
    intro x hx y hy hne
    rw [Function.onFun,Finset.disjoint_left]
    intro z hz hz'
    exact hne (rotate_inj i (decode_unique (hf x hx z hz).1 (hf y hy z hz').1))
  have hc : ((S.biUnion f).card:ℝ) ≤ 8*cost q R h₀ := by
    apply cost_bound _ hr hh hq
    intro z hz
    obtain ⟨x,hx,hz'⟩ := mem_biUnion.mp hz
    exact (hf x hx z hz').2
  apply le_trans _ hc
  rw [card_biUnion hd,Nat.cast_sum]
  calc
    _ = ∑ _ ∈ S, q.mass := by simp
    _ ≤ _ := sum_le_sum hsize

end TwoMarked.Distinguished
