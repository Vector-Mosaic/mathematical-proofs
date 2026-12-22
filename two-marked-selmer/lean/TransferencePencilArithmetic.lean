import TransferencePencilRoot
import PackingGrowth

/-! # Small rank-one matrices

At fixed diagonal with nonzero product, the off-diagonal entries form
a signed factorization. Zero products are counted separately. -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

variable {α β : Type*}

theorem cover (S : Finset α) (T : Finset β) (P : β → α → Prop) {C : ℝ}
    (h : ∀ a ∈ S, ∃ b ∈ T, P b a)
    (hk : ∀ b ∈ T, ∀ F : Finset α, F ⊆ S → (∀ a ∈ F, P b a) → (F.card:ℝ) ≤ C) :
    (S.card : ℝ) ≤ T.card * C := by
  let F (b) := S.filter (P b)
  have hs : S ⊆ T.biUnion F := by
    intro a ha
    obtain ⟨b,hb,hp⟩ := h a ha
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ha,hp⟩⟩
  have hi := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ((∑ b ∈ T, (F b).card : ℕ) : ℝ) := Nat.cast_le.mpr hi
    _ = ∑ b ∈ T, ((F b).card:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _ ∈ T, C := sum_le_sum fun b hb =>
      hk b hb _ (filter_subset _ _) (fun a ha => (mem_filter.mp ha).2)
    _ = _ := by simp

def segment (D : ℝ) := Icc (-⌊D⌋ : ℤ) ⌊D⌋

theorem mem_segment {D : ℝ} {a : ℤ} : a ∈ segment D ↔ |(a:ℝ)| ≤ D := by
  rw [segment,mem_Icc, ← neg_le, ← max_le_iff, max_comm, ← abs_eq_max_neg, Int.le_floor,Int.cast_abs]

theorem segment_size {D : ℝ} (h : 1 ≤ D) : ((segment D).card : ℝ) ≤ 3*D := by
  rw [segment,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg
    (by have h' : 1 ≤ ⌊D⌋ := Int.le_floor.mpr (by simpa using h); omega)]
  push_cast
  linarith [Int.floor_le D]

private theorem det_dvd {u : Block} (h : det u = 0) :
    u 0 1 ∣ u 0 0 * u 1 1 :=
  ⟨u 1 0, sub_eq_zero.mp h⟩

private theorem matrix_ext {u v : Block} (h₀ : u 0 0 = v 0 0) (h₁ : u 0 1 = v 0 1)
    (h₂ : u 1 0 = v 1 0) (h₃ : u 1 1 = v 1 1) : u = v := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃

theorem fixed_diagonal (S : Finset Block) {a b : ℤ} (hn : a*b ≠ 0)
    (hs : ∀ u ∈ S, det u = 0) (he : ∀ u ∈ S, u 0 0 = a ∧ u 1 1 = b) :
    (S.card:ℝ) ≤ 2*((a*b).natAbs.divisors.card:ℝ) := by
  let T := (univ : Finset Bool) ×ˢ (a*b).natAbs.divisors
  let f (u : Block) := (decide (u 0 1 < 0),(u 0 1).natAbs)
  have ht (u) (hu : u ∈ S) : f u ∈ T := by
    refine mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr hn⟩⟩
    apply Int.natAbs_dvd_natAbs.mpr
    rw [← (he u hu).1,← (he u hu).2]
    exact det_dvd (hs u hu)
  have h (u) (hu : u ∈ S) : a*b = u 0 1 * u 1 0 := by
    rw [← (he u hu).1,← (he u hu).2]
    exact sub_eq_zero.mp (hs u hu)
  have hi : Set.InjOn f S := by
    intro u hu v hv huv
    simp only [f,Prod.mk.injEq,decide_eq_decide] at huv
    have heq : u 0 1 = v 0 1 := by omega
    refine matrix_ext ((he u hu).1.trans (he v hv).1.symm) heq ?_
      ((he u hu).2.trans (he v hv).2.symm)
    have hn' : u 0 1 ≠ 0 := by
      intro hz
      exact hn (by rw [h u hu,hz,zero_mul])
    exact mul_left_cancel₀ hn' (by rw [← h u hu, heq, h v hv])
  have hb : (S.card : ℝ) ≤ (T.card:ℝ) := Nat.cast_le.mpr (card_le_card_of_injOn f ht hi)
  simpa [T] using hb

private theorem one_mem {D : ℝ} {a b : ℤ}
    (ha : |(a:ℝ)| ≤ D) (hb : |(b:ℝ)| ≤ D) (hz : a*b = 0) : a+b ∈ segment D := by
  rw [mem_segment]
  rcases mul_eq_zero.mp hz with rfl|rfl
  · rwa [zero_add]
  · rwa [add_zero]

private theorem one_eq {a b c d : ℤ} (h : a*b = 0) (k : c*d = 0)
    (hs : a = 0 ↔ c = 0) (he : a+b = c+d) : a = c ∧ b = d := by
  have := mul_eq_zero.mp h
  have := mul_eq_zero.mp k
  omega

theorem zero_product (S : Finset Block) {D : ℝ} (hD : 1 ≤ D)
    (hs : ∀ u ∈ S, Bounded D u ∧ det u = 0) (hz : ∀ u ∈ S, u 0 0 * u 1 1 = 0) :
    (S.card:ℝ) ≤ 36*D^2 := by
  let T := (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ segment D ×ˢ segment D
  let f (u : Block) := (decide (u 0 0 = 0),decide (u 0 1 = 0),u 0 0+u 1 1,u 0 1+u 1 0)
  have h (u) (hu : u ∈ S) : u 0 1 * u 1 0 = 0 :=
    (sub_eq_zero.mp (hs u hu).2).symm.trans (hz u hu)
  have ht (u) (hu : u ∈ S) : f u ∈ T := by
    have hb := (hs u hu).1
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨one_mem (hb _ _) (hb _ _) (hz u hu),one_mem (hb _ _) (hb _ _) (h u hu)⟩⟩⟩
  have hi : Set.InjOn f S := by
    intro u hu v hv huv
    simp only [f,Prod.mk.injEq,decide_eq_decide] at huv
    obtain ⟨h₁,h₂⟩ := one_eq (hz u hu) (hz v hv) huv.1 huv.2.2.1
    obtain ⟨h₃,h₄⟩ := one_eq (h u hu) (h v hv) huv.2.1 huv.2.2.2
    exact matrix_ext h₁ h₃ h₄ h₂
  have hb : (S.card : ℝ) ≤ (T.card:ℝ) := Nat.cast_le.mpr (card_le_card_of_injOn f ht hi)
  have hw := segment_size hD
  refine hb.trans ?_
  simp only [T,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ) ≤ (segment D).card) hw]

theorem rank_one {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r D : ℝ, 1 ≤ r → 1 ≤ D → D ≤ 4*r^2 →
      ∀ S : Finset Block, (∀ u ∈ S, Bounded D u ∧ det u = 0) →
        (S.card:ℝ) ≤ K * r^ε * D^2 := by
  have h₀ : 0 < ε / 4 := by linarith
  obtain ⟨C,hC,hdiv⟩ := Packing.divisor_growth 1 h₀
  let A := C * (16:ℝ)^(ε/4)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨36 + 18*A,by positivity,?_⟩
  intro r D hr hD hD' S hs
  let U := S.filter fun u => u 0 0 * u 1 1 = 0
  let V := S.filter fun u => u 0 0 * u 1 1 ≠ 0
  have hu := zero_product U hD (fun u h => hs u (mem_filter.mp h).1)
    (fun u h => (mem_filter.mp h).2)
  have hd (a b : ℤ) (ha : a ∈ segment D) (hb : b ∈ segment D) (hn : a*b ≠ 0) :
      ((a*b).natAbs.divisors.card:ℝ) ≤ A*r^ε := by
    have hbnd : ((a*b).natAbs:ℝ) ≤ 16*r^4 := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_mul,abs_mul]
      calc
        _ ≤ D * D := mul_le_mul (mem_segment.mp ha) (mem_segment.mp hb) (by positivity)
          (by positivity)
        _ ≤ (4*r^2)*(4*r^2) := mul_self_le_mul_self (by positivity) hD'
        _ = _ := by ring
    have ht := hdiv _ (Int.natAbs_pos.mpr hn)
    rw [pow_one] at ht
    calc
      _ ≤ C * (16*r^4)^(ε/4) := ht.trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hbnd h₀.le) hC.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
          show (↑(4:ℕ):ℝ) * (ε/4) = ε by push_cast; ring]
        unfold A
        ring
  have hv : (V.card : ℝ) ≤ ((segment D ×ˢ segment D).card:ℝ) * (2*(A*r^ε)) := by
    apply cover V _ (fun c u => u 0 0 = c.1 ∧ u 1 1 = c.2)
    · intro u h
      have hb := (hs u (mem_filter.mp h).1).1
      exact ⟨(u 0 0,u 1 1),mem_product.mpr
        ⟨mem_segment.mpr (hb _ _),mem_segment.mpr (hb _ _)⟩,rfl,rfl⟩
    rintro ⟨a,b⟩ hab F hF he
    rcases F.eq_empty_or_nonempty with h|⟨u,hu⟩
    · rw [h,card_empty,Nat.cast_zero]
      positivity
    have hn : a*b ≠ 0 := by
      rw [← (show u 0 0 = a from (he u hu).1), ← (show u 1 1 = b from (he u hu).2)]
      exact (mem_filter.mp (hF hu)).2
    exact (fixed_diagonal F hn (fun v h => (hs _ (mem_filter.mp (hF h)).1).2) he).trans
      (mul_le_mul_of_nonneg_left (hd _ _ (mem_product.mp hab).1 (mem_product.mp hab).2 hn)
        (by norm_num))
  rw [card_product,Nat.cast_mul] at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (by positivity) (segment_size hD)) (by positivity))
  have hev : U.card + V.card = S.card := card_filter_add_card_filter_not _
  rw [← hev,Nat.cast_add]
  calc
    _ ≤ 36*D^2 * r^ε + (3*D * (3*D)) * (2*(A*r^ε)) :=
      add_le_add (hu.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hr hε.le))) hv'
    _ = _ := by ring

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.rank_one
