import IncidenceGramCountBounds
import TransferenceConicBounds

/-! # One inexpensive exceptional slice and many regular slices -/
noncomputable section
namespace TwoMarked.Incidence.Gram

open Finset
open scoped Classical

def ConicCost (W : ℤ) (L : ℝ) : Prop :=
  ∀ a b c d e f : ℤ, |a| ≤ 6*W^5 → |b| ≤ 6*W^5 → |c| ≤ 6*W^5 →
    |d| ≤ 6*W^5 → |e| ≤ 6*W^5 → |f| ≤ 6*W^5 →
    a*c-b^2 ≠ 0 → 4*(a*c-b^2)*f-c*d^2+2*b*d*e-a*e^2 ≠ 0 →
    ∀ S : Finset (ℤ × ℤ), (∀ x ∈ S, |x.1| ≤ 6*W^5 ∧ |x.2| ≤ 6*W^5 ∧
      a*x.1^2+2*b*x.1*x.2+c*x.2^2+d*x.1+e*x.2+f=0) → (S.card:ℝ) ≤ L

def interval (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) R

theorem interval_card (R : ℕ) : (interval R).card = 2*R+1 := by
  rw [interval,Int.card_Icc]
  omega

theorem interval_mem {x : ℤ} {R : ℕ} : x ∈ interval R ↔ |x| ≤ (R:ℤ) := by
  rw [interval,mem_Icc,abs_le]

namespace Frame.Chart
variable {A : Frame} {W : ℤ} {L : ℝ} {R : ℕ} (s : A.Chart)

theorem exceptional (S : Finset Row)
    (hs : ∀ z ∈ S, A.Solves z ∧ (∀ i, |z i| ≤ (R:ℤ)) ∧ s.crit (z s.i) = 0) :
    S.card ≤ 4*(2*R+1) := by
  by_cases hn : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨w,hw⟩ := hn
  have he (z) (hz : z ∈ S) : z s.i = w s.i :=
    s.crit_injective ((hs z hz).2.2.trans (hs w hw).2.2.symm)
  have hi : Set.InjOn s.coords (↑S) :=
    fun z hz t ht => s.coords_inj (hs z hz).1.1 (hs t ht).1.1 ((he z hz).trans (he t ht).symm)
  let X (i) := (interval R).image (s.slot i (w s.i))
  have hx (i) : (X i).card ≤ 2*R+1 := card_image_le.trans_eq (interval_card R)
  rw [← card_image_of_injOn hi]
  refine (Conic.crude s.a s.b s.g (s.lin s.P) (s.lin s.Q) (s.const (w s.i))
    s.nondegenerate (X s.j) (X s.k) _ ?_).trans ?_
  swap
  · have := hx s.j
    have := hx s.k
    omega
  intro x hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  rw [← he z hz]
  exact ⟨mem_image.mpr ⟨z s.j,interval_mem.mpr ((hs z hz).2.1 _),by rw [coords,he z hz]⟩,
    mem_image.mpr ⟨z s.k,interval_mem.mpr ((hs z hz).2.1 _),by rw [coords,he z hz]⟩,
    s.val_zero (hs z hz).1⟩

theorem regular (h : A.Bounded W) (hc : ConicCost W L) (hL : 0 < L)
    (θ : ℤ) (hθ : |θ| ≤ W) (S : Finset Row)
    (hs : ∀ z ∈ S, A.Solves z ∧ (∀ i, |z i| ≤ W) ∧ z s.i = θ ∧ s.crit (z s.i) ≠ 0) :
    (S.card:ℝ) ≤ L := by
  by_cases hn : S.Nonempty
  case neg => simpa [not_nonempty_iff_eq_empty.mp hn] using hL.le
  obtain ⟨w,hw⟩ := hn
  have ht : s.crit θ ≠ 0 := by rw [← (hs w hw).2.2.1]; exact (hs w hw).2.2.2
  have hi : Set.InjOn s.coords (↑S) := fun z hz t ht' =>
    s.coords_inj (hs z hz).1.1 (hs t ht').1.1 ((hs z hz).2.2.1.trans (hs t ht').2.2.1.symm)
  rw [← card_image_of_injOn hi]
  apply hc s.a s.b s.g (s.lin s.P) (s.lin s.Q) (s.const θ)
    (s.form_bound h _ _) (s.form_bound h _ _) (s.form_bound h _ _)
    (s.linear_bound h _) (s.linear_bound h _) (s.const_bound h hθ) s.nondegenerate ht
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hsol,hz,he,_⟩ := hs z hz
  rw [← he]
  exact ⟨s.slot_bound h _ (hz _) (hz _),s.slot_bound h _ (hz _) (hz _),s.val_zero hsol⟩

include s in
theorem count (h : A.Bounded W) (hc : ConicCost W L) (hL : 0 < L)
    (hR : (R:ℤ) ≤ W) (S : Finset Row)
    (hs : ∀ z ∈ S, A.Solves z ∧ (∀ i, |z i| ≤ (R:ℤ))) :
    (S.card:ℝ) ≤ (4 + L)*(2*(R:ℝ)+1) := by
  let bad (z : Row) := s.crit (z s.i) = 0
  let F := S.filter fun z => ¬ bad z
  have hb : ((S.filter bad).card:ℝ) ≤ 4*(2*(R:ℝ)+1) := by
    have hb := s.exceptional (R := R) (S.filter bad) fun z hz =>
      ⟨(hs z (mem_filter.mp hz).1).1,(hs z (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
    exact_mod_cast hb
  have hg : (F.card:ℝ) ≤ L*(2*(R:ℝ)+1) := by
    have hm : Set.MapsTo (fun z : Row => z s.i) ↑F ↑(interval R) :=
      fun z hz => interval_mem.mpr ((hs z (mem_filter.mp hz).1).2 _)
    rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ interval R, L := by
        refine sum_le_sum fun θ hθ => s.regular h hc hL θ ((interval_mem.mp hθ).trans hR) _ ?_
        intro z hz
        obtain ⟨hz,he⟩ := mem_filter.mp hz
        obtain ⟨hz,hn⟩ := mem_filter.mp hz
        exact ⟨(hs z hz).1,fun i => ((hs z hz).2 i).trans hR,he,hn⟩
      _ = _ := by rw [sum_const,nsmul_eq_mul,interval_card,mul_comm L]; push_cast; rfl
  rw [← card_filter_add_card_filter_not bad,Nat.cast_add,add_mul]
  exact add_le_add hb hg

end Frame.Chart
end TwoMarked.Incidence.Gram

