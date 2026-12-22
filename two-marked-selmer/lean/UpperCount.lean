import FrequencyVolume

/-! # Exceptional labels for the non-strict upper bound

The cubic is tested over the rationals. Scaling a root by four makes it integral.
The signed square-root choice then gives a bounded fibre over (a,r,s,4x). -/

noncomputable section
open scoped Classical
open Finset
namespace TwoMarked.UpperBound

def cubic {K : Type} [Field K] (x : Label) (z : K) : K :=
  (z - x.2.2.1) * (z - x.2.2.2) * (z - third x) + (x.1*z+x.2.1)^2/4

def Reducible (x : Label) : Prop := ∃ z : ℚ, cubic x z = 0

def Repeated (x : Label) : Prop := x.2.2.1 = x.2.2.2 ∨
  x.2.2.1 = third x ∨ x.2.2.2 = third x

def ScaledRoot (x : Label) (t : ℤ) : Prop :=
  (t - 4*x.2.2.1) * (t - 4*x.2.2.2) * (t - 4*third x) = -(x.1*t+4*x.2.1)^2

open Polynomial in
theorem scaled_root {x : Label} (h : Reducible x) : ∃ t : ℤ, ScaledRoot x t := by
  obtain ⟨z,hz⟩ := h
  have hi : IsIntegral ℤ (4*z) := by
    let f : ℤ[X] := X^3 + (C x.1^2*X^2 +
      C (16*(model x).a₄)*X + C (64*(model x).a₆) +
      C (8*x.1*x.2.1)*X + C (16*x.2.1^2))
    refine ⟨f, ?_, ?_⟩
    · unfold f
      apply monic_X_pow_add
      compute_degree
      norm_num
    · simp only [f, eval₂_pow, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, model]
      simp only [algebraMap_int_eq,eq_intCast]
      push_cast
      simp only [cubic, third] at hz
      simp only [third]
      push_cast at *
      linear_combination 64 * hz
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [algebraMap_int_eq, eq_intCast] at ht
  refine ⟨t, ?_⟩
  unfold ScaledRoot
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ht]
  unfold cubic at hz
  linear_combination 64 * hz

theorem root_bound {H : ℕ} {x : Label} {t : ℤ} (hx : x ∈ Frequency.raw H)
    (ht : ScaledRoot x t) : t.natAbs ≤ 32 * H^2 := by
  obtain ⟨ha,hb,hr,hs,hh⟩ := Frequency.mem_raw.mp hx
  by_contra! h
  have h0 : 0 < t.natAbs := by omega
  have hbnd (z : ℤ) (hz : z.natAbs ≤ H^2) : t.natAbs ≤ 2*(t-4*z).natAbs := by
    have e := Int.natAbs_add_le (t-4*z) (4*z)
    rw [sub_add_cancel, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl] at e
    omega
  have hlin : (x.1*t+4*x.2.1).natAbs ≤ 2 * H * t.natAbs := by
    apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
    calc
      _ ≤ H*t.natAbs + 4*H^3 := by gcongr
      _ = H*t.natAbs + H*(4*H^2) := by ring
      _ ≤ H*t.natAbs + H*t.natAbs := by gcongr; omega
      _ = _ := by ring
  apply h.not_ge
  apply Nat.le_of_mul_le_mul_right (c := t.natAbs^2) _ (by positivity)
  calc
    _ = t.natAbs*t.natAbs*t.natAbs := by ring
    _ ≤ 2*(t-4*x.2.2.1).natAbs * (2*(t-4*x.2.2.2).natAbs) * (2*(t-4*third x).natAbs) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hbnd _ hr) (hbnd _ hs)) (hbnd _ hh)
    _ = 8 * ((t-4*x.2.2.1)*(t-4*x.2.2.2)*(t-4*third x)).natAbs := by
      simp only [Int.natAbs_mul]
      ring
    _ = 8 * (x.1*t+4*x.2.1).natAbs^2 := by
      rw [show _ = _ from ht, Int.natAbs_neg, Int.natAbs_pow]
    _ ≤ 8 * (2 * H * t.natAbs)^2 := by gcongr
    _ = _ := by ring

private def root (x : Label) : ℤ :=
  if h : Reducible x then (scaled_root h).choose else 0

private theorem root_spec {x : Label} (h : Reducible x) : ScaledRoot x (root x) := by
  rw [root, dite_eq_left h]
  exact (scaled_root h).choose_spec

private def rootCode (x : Label) : ℤ × ℤ × ℤ × ℤ × Bool :=
  (x.1,x.2.2.1,x.2.2.2,root x,decide (x.1 * root x + 4*x.2.1 < 0))

private theorem rootCode_inj {x y : Label} (hx : Reducible x) (hy : Reducible y)
    (he : rootCode x = rootCode y) : x = y := by
  rcases x with ⟨a,b,r,s⟩
  rcases y with ⟨a',b',r',s'⟩
  simp only [rootCode, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,ht,hsgn⟩ := he
  have h₁ := root_spec hx
  have h₂ := root_spec hy
  simp only [ScaledRoot, third, ht] at h₁ h₂
  rw [ht, decide_eq_decide] at hsgn
  have hh := sq_eq_sq_iff_eq_or_eq_neg.mp (neg_injective (h₁.symm.trans h₂))
  have : b = b' := by omega
  rw [this]

theorem reducible_count {F : Finset Label} {H : ℕ} (hs : F ⊆ Frequency.raw H) (hH : 1 ≤ H) :
    (F.filter Reducible).card ≤ 3510 * H^7 := by
  have hc : (F.filter Reducible).card ≤
      (box H ×ˢ box (H^2) ×ˢ box (H^2) ×ˢ box (32*H^2) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn rootCode
    · intro x hx
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      have hb := Frequency.mem_raw.mp (hs hx)
      simp only [rootCode, coe_product, Set.mem_prod, mem_coe, mem_box, mem_univ, and_true]
      exact ⟨hb.1,hb.2.2.1,hb.2.2.2.1,root_bound (hs hx) (root_spec hr)⟩
    · exact fun _ hx _ hy he => rootCode_inj (mem_filter.mp hx).2 (mem_filter.mp hy).2 he
  refine hc.trans ?_
  simp only [card_product, Frequency.card_box, card_univ, Fintype.card_bool]
  have hH₂ : 1 ≤ H^2 := one_le_pow₀ hH
  calc
    _ ≤ 3*H * (3*H^2 * (3*H^2 * (65*H^2 * 2))) := by gcongr <;> omega
    _ = _ := by ring

def repeatLabel (a b r : ℤ) (j : Fin 3) : Label :=
  if j = 0 then (a,b,r,r) else if j = 1 then (a,b,r,-2*r) else (a,b,-2*r,r)

theorem repeated_label {x : Label} (he : Repeated x) :
    ∃ r : ℤ, (r = x.2.2.1 ∨ r = x.2.2.2) ∧ ∃ j, x = repeatLabel x.1 x.2.1 r j := by
  rcases x with ⟨a,b,r,s⟩
  simp only [Repeated, third] at he
  rcases he with h|h|h
  · exact ⟨r, Or.inl rfl, 0, by rw [h]; rfl⟩
  · exact ⟨r, Or.inl rfl, 1, by rw [show s = -2*r by omega]; rfl⟩
  · exact ⟨s, Or.inr rfl, 2, by rw [show r = -2*s by omega]; rfl⟩

theorem repeated_count {F : Finset Label} {H : ℕ} (hs : F ⊆ Frequency.raw H) (hH : 1 ≤ H) :
    (F.filter Repeated).card ≤ 81 * H^6 := by
  have hc : (F.filter Repeated).card ≤
      (box H ×ˢ box (H^3) ×ˢ box (H^2) ×ˢ (univ : Finset (Fin 3))).card := by
    apply card_le_card_of_surjOn (fun v => repeatLabel v.1 v.2.1 v.2.2.1 v.2.2.2)
    intro x hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    obtain ⟨r,h,j,hj⟩ := repeated_label hr
    obtain ⟨ha,hb,h₁,h₂,_⟩ := Frequency.mem_raw.mp (hs hx)
    refine ⟨(x.1,x.2.1,r,j), ?_,hj.symm⟩
    simp only [mem_coe,mem_product,mem_box,mem_univ,and_true]
    exact ⟨ha,hb,h.elim (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂)⟩
  refine hc.trans ?_
  simp only [card_product, Frequency.card_box, card_univ, Fintype.card_fin]
  have hH₂ : 1 ≤ H^2 := one_le_pow₀ hH
  have hH₃ : 1 ≤ H^3 := one_le_pow₀ hH
  calc
    _ ≤ 3*H * (3*H^3 * (3*H^2 * 3)) := by gcongr <;> omega
    _ = _ := by ring

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.reducible_count
#print axioms TwoMarked.UpperBound.repeated_count
