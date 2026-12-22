import QuarticTensor
import TransferenceQuarticBasic

/-! Controlled archimedean size of the coefficient map, uniformly in the slot. -/

noncomputable section
namespace TwoMarked.QuarticGap

open Orbit Matrix
variable {K : Type} [NormedField K] {B : Mat K} {H : ℝ}

theorem slice_entry_bound (h : ∀ i j, ‖B i j‖ ≤ H)
    {x y u v : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (i j : Fin 2) : ‖slice B x y u v i j‖ ≤ 4 * H := by
  have hr (k : Fin 4) : ‖row x y u v k‖ ≤ 1 := by
    have aux {a b : K} (h₁ : ‖a‖ ≤ 1) (h₂ : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
      (norm_mul_le_of_le h₁ h₂).trans (by norm_num)
    fin_cases k
    · exact aux hx hu
    · exact aux hx hv
    · exact aux hy hu
    · exact aux hy hv
  have he (k : Fin 4) : ‖row x y u v k * B k (coord (i,j))‖ ≤ H := by
    simpa only [one_mul] using norm_mul_le_of_le (hr k) (h k (coord (i,j)))
  change ‖∑ k, row x y u v k * B k (coord (i,j))‖ ≤ _
  calc
    _ ≤ ∑ k : Fin 4, H := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => he k)
    _ = _ := by simp

theorem slice_det_bound (h : ∀ i j, ‖B i j‖ ≤ H)
    {x y u v : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖(slice B x y u v).det‖ ≤ 32 * H^2 := by
  rw [Matrix.det_fin_two]
  have he := slice_entry_bound h hx hy hu hv
  apply (norm_sub_le_of_le (norm_mul_le_of_le (he 0 0) (he 1 1))
    (norm_mul_le_of_le (he 0 1) (he 1 0))).trans
  exact le_of_eq (by ring)

private def Quad.Bounded (q : Quad K) (M : ℝ) :=
  ‖q.a‖ ≤ M ∧ ‖q.b‖ ≤ M ∧ ‖q.c‖ ≤ M

private theorem leftQuad_bound (h : ∀ i j, ‖B i j‖ ≤ H)
    {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (leftQuad B u v).Bounded (96 * H^2) := by
  have h1 : ‖(1:K)‖ ≤ 1 := norm_one.le
  have h0 : ‖(0:K)‖ ≤ 1 := by simp
  have h10 := slice_det_bound h h1 h0 hu hv
  have h11 := slice_det_bound h h1 h1 hu hv
  have h01 := slice_det_bound h h0 h1 hu hv
  unfold Quad.Bounded leftQuad quad
  exact ⟨h10.trans (by nlinarith [sq_nonneg H]),
    (norm_sub_le_of_le (norm_sub_le_of_le h11 h10) h01).trans (le_of_eq (by ring)),
    h01.trans (by nlinarith [sq_nonneg H])⟩

private theorem mid_bound {A M C : Quad K} (ha : A.Bounded (96*H^2))
    (hm : M.Bounded (96*H^2)) (hc : C.Bounded (96*H^2)) :
    (qmid A M C).Bounded (288*H^2) := by
  exact ⟨(norm_sub_le_of_le (norm_sub_le_of_le hm.1 ha.1) hc.1).trans (le_of_eq (by ring)),
    (norm_sub_le_of_le (norm_sub_le_of_le hm.2.1 ha.2.1) hc.2.1).trans (le_of_eq (by ring)),
    (norm_sub_le_of_le (norm_sub_le_of_le hm.2.2 ha.2.2) hc.2.2).trans (le_of_eq (by ring))⟩

private theorem disc_bound_quad {A M C : Quad K} (ha : A.Bounded (96*H^2))
    (hm : M.Bounded (288*H^2)) (hc : C.Bounded (96*H^2)) :
    CoeffBound (discrQuad A M C) (359424 * H^4) := by
  obtain ⟨ha,hb,hc'⟩ := ha
  obtain ⟨hd,he,hf⟩ := hm
  obtain ⟨hg,hh,hi⟩ := hc
  have h2 : ‖(2:K)‖ ≤ 2 := by simpa using Nat.norm_cast_le (α := K) (2 : ℕ)
  have h4 : ‖(4:K)‖ ≤ 4 := by simpa using Nat.norm_cast_le (α := K) (4 : ℕ)
  simp only [CoeffBound, discrQuad, sq]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply le_trans
    · repeat' first | assumption | apply norm_add_le_of_le | apply norm_sub_le_of_le |
        apply norm_mul_le_of_le
    · nlinarith only [show 0 ≤ H^4 by positivity]

theorem coeffBound_quarticOf (h : ∀ i j, ‖B i j‖ ≤ H) (i : Fin 4) :
    CoeffBound (quarticOf B i) (359424*H^4) := by
  have h' : ∀ j k, ‖orient B i j k‖ ≤ H := by
    intro j k
    fin_cases i <;> exact h _ _
  have h1 : ‖(1:K)‖ ≤ 1 := norm_one.le
  have h0 : ‖(0:K)‖ ≤ 1 := by simp
  exact disc_bound_quad (leftQuad_bound h' h1 h0)
    (mid_bound (leftQuad_bound h' h1 h0) (leftQuad_bound h' h1 h1)
      (leftQuad_bound h' h0 h1))
    (leftQuad_bound h' h0 h1)

end TwoMarked.QuarticGap

