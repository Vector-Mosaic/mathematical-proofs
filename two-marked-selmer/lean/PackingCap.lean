import PackingSelection
import PackingPoints

/-! # The price of a single omitted mark

Count labels that retain the same indexed point on the same short model.
The other index and the cap are fixed. The rank estimate applies directly
to the count in the cap. The class-group bound then replaces the rank
by a power of the cubic field discriminant. -/

noncomputable section
namespace TwoMarked.Packing
open Division ClassBound Repulsion Finset
open scoped RealInnerProductSpace

/-- The bound holds for any finite subcollection of the fibre. -/
def Fibre (N : ℕ) (x : Label) (i : Fin 2) (j : Fin 3) (S : Finset Label) : Prop :=
  ∀ y ∈ S, y ∈ below Set.univ N ∧ coeff y = coeff x ∧
    mark y i.castSucc = mark x i.castSucc ∧ Selected y i j

theorem Fibre.inject {N : ℕ} {x : Label} {i : Fin 2} {j : Fin 3}
    {S : Finset Label} (h : Fibre N x i j S) :
    Set.InjOn (fun y => mark y j) (S : Set Label) := by
  intro y hy z hz he
  obtain ⟨_,_,hm,hd,hd',_⟩ := h y hy
  exact recover_marks hd hd' (hm.trans (h z hz).2.2.1.symm) he

private theorem cost {R L d : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (hd : 1 ≤ d) (h : R ≤ L * d^(0.2785:ℝ)) :
    R^(0.1978:ℝ) ≤ L^(0.1978:ℝ) * d^(0.0551:ℝ) := by
  have hd' := zero_le_one.trans hd
  apply (Real.rpow_le_rpow hR h (show (0:ℝ) ≤ 0.1978 by norm_num)).trans
  rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul hd']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (by positivity)

theorem cap_discriminant
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Label), x ∈ below Set.univ N →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      (∃ z : K, z^3 + (coeff x).1*z + (coeff x).2 = 0 ∧
        Algebra.adjoin ℚ ({z}:Set K) = ⊤) →
      ∀ (i : Fin 2) (j : Fin 3) (S : Finset Label), Fibre N x i j S →
        (S.card : ℝ) ≤ C * (Nat.nthRoot 12 N:ℝ)^ε * (D K)^(0.0551:ℝ) := by
  obtain ⟨L,hL,hclass⟩ := pointwise_bound
  obtain ⟨C,hC,hcap⟩ := integral_cap_bound (half_pos hε)
  obtain ⟨U,hU,hRank⟩ := rank_growth short_rank_bound (half_pos hε)
  refine ⟨C * U * 40^ε * L^(0.1978:ℝ), by positivity, ?_⟩
  intro N x hx K _ _ hd hgen i j S hS
  by_cases he : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    have := one_le_D K
    positivity
  obtain ⟨y,hy⟩ := he
  let A := (coeff x).1
  let B := (coeff x).2
  let H := (Nat.nthRoot 12 N:ℝ)
  have hH : 1 ≤ H := by unfold H; exact_mod_cast pos_root hx
  have hHp := zero_lt_one.trans_le hH
  have hH' : 1 ≤ 40*H := by linarith
  have hδ : (Component.short A B).Δ ≠ 0 := by
    change (Division.short x).Δ ≠ 0
    rw [short_discriminant]
    exact mul_ne_zero (by decide) (mem_below.mp hx).2.2
  let hE := curve_elliptic hδ
  let z := -heightDirection (curve A B) (point A B (mark x i.castSucc))
  have hz : ‖z‖ = 1 := by
    obtain ⟨_,hc,hm,_,_,hsel⟩ := hS y hy
    have hn := (hsel A B hc).1
    rw [hm] at hn
    exact (norm_neg _).trans hn
  have hpoints (w : ℤ × ℤ) (hw : w ∈ S.image (fun a => mark a j)) :
      w.2^2=w.1^3+A*w.1+B ∧ |(w.1:ℝ)| ≤ (40*H)^2 ∧ |(w.2:ℝ)| ≤ (40*H)^3 ∧
        1/2 ≤ ⟪heightDirection (curve A B) (point A B w),z⟫ := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hv',hc,hm,_,_,hsel⟩ := hS v hv
    have hn := (hsel A B hc).2
    rw [hm] at hn
    exact ⟨by rw [mark_equation, hc],(mark_size hv' j).1,(mark_size hv' j).2,hn⟩
  obtain ⟨ha,hb⟩ := coefficients_below hx (pos_root hx)
  have hct := hcap _ _ _ hH' ha hb hδ _ z hz hpoints
  rw [card_image_of_injOn hS.inject] at hct
  have hr := hRank K hd _ _ _ hH' ha hb hgen 0.1978 (by norm_num) (by norm_num)
  have hc := cost (by positivity) hL (one_le_D K) (hclass K hd)
  calc
    _ ≤ _ := hct
    _ ≤ C * (40*H)^(ε/2) * (U * (40*H)^(ε/2) * (L^(0.1978:ℝ) * D K^(0.0551:ℝ))) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
        (by positivity)
    _ = _ := by
      rw [show (Nat.nthRoot 12 N:ℝ)^ε = H^(ε/2) * H^(ε/2) by
        rw [← Real.rpow_add hHp, add_halves]]
      rw [Real.mul_rpow (by norm_num) hHp.le,
        show (40:ℝ)^ε = (40:ℝ)^(ε/2) * (40:ℝ)^(ε/2) by
          rw [← Real.rpow_add (by norm_num : (0:ℝ) < 40), add_halves]]
      ring

#print axioms cap_discriminant

end TwoMarked.Packing
