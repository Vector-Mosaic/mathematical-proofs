import BidegreeScale

/-!
# Counting the rank-three part
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

variable {α : Type} {p R T e k M : ℕ} {X Y : α → ℤ} {n : Normal} {r : Fin 4}

def AtNormal (p R : ℕ) (X Y : α → ℤ) (n : Normal) (t : α × Form) : Prop :=
  Valid p R X Y t ∧ ¬Low (mat t.2) ∧ Kills n (mat t.2)

theorem high_normal_count (hp : p.Prime) (hR : R ≤ dualRadius p)
    (hM : 6*R^3 ≤ p^4*M^6) (hk : k ≤ M) (he : e ∈ shell k)
    (hn : Primitive n) (hr : large n r) (hne : n r = (e:ℤ))
    (S : Finset (α × Form)) (hi : FlagInj p X Y S) (hS : ∀ t ∈ S, AtNormal p R X Y n t) :
    S.card * k^10 ≤ (532802*p)*(433^5*M^10) := by
  by_cases ht : S.Nonempty
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨⟨_,_,hz,_⟩,hl,hk'⟩ := hS t ht
    have hpos : 0 < e := (Nat.zero_le _).trans_lt (mem_Ioc.mp he).1
    let : NeZero e := ⟨hpos.ne'⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let D := hyperStep p e
    have hs : 6*(27*D)^3 < p^4*e^2 := hyperStep_small hp hpos
    have h₀ := normal_range hz hl hn hk' r
    rw [hne,Int.natAbs_natCast] at h₀
    have hT : 27*D ≤ dualRadius p :=
      (power_reflect (by decide : 0 < 3) (show (27*D)^3 ≤ R^3 by omega)).trans hR
    have hc : S.card ≤ (532802*p) * (digitBox 5 R D).card := by
      apply card_le_mul_card_image_of_maps_to (f:=fun t => hyperCode R D r t.2)
        (fun t ht => hyperCode_mem (hS t ht).1.2.2.1)
      intro v _
      apply hyper_cell_count hp hR hn hr hne hT hs _ (flag_subset hi (filter_subset _ _))
      · intro a ha
        have h := hS a (mem_filter.mp ha).1
        exact ⟨h.1,h.2.2⟩
      · intro a ha b hb
        exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    calc
      _ ≤ _ := Nat.mul_le_mul_right (k^10) hc
      _ = (532802*p)*((digitBox 5 R D).card*k^10) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (hyper_boxes hM he hk)
  · simp [not_nonempty_iff_eq_empty.mp ht]

lemma normal_signed (hn : Primitive n) (hr : large n r) (e : ℕ) (he : (n r).natAbs = e)
    {z : Form} (h : Kills n (mat z)) :
    ∃ m ∈ normalBox e, let v := m ∘ (flipPerm r).symm
      Primitive v ∧ large v r ∧ v r = (e:ℤ) ∧ Kills v (mat z) := by
  have he' : (e:ℤ) = |n r| := by rw [←he,Int.natCast_natAbs]
  rcases le_total 0 (n r) with h₁|h₁
  · refine ⟨n ∘ flipPerm r,normalBox_mem ?_ ?_,?_⟩
    · intro i
      rw [he']
      exact hr.2 _
    · rw [Function.comp_apply,flip_end,he',abs_of_nonneg h₁]
    · have hh : (n ∘ flipPerm r) ∘ (flipPerm r).symm = n := by funext i; simp
      rw [hh]
      exact ⟨hn,hr,by rw [he',abs_of_nonneg h₁],h⟩
  · refine ⟨(-n) ∘ flipPerm r,normalBox_mem ?_ ?_,?_⟩
    · intro i
      rw [he',Function.comp_apply,Pi.neg_apply,abs_neg]
      exact hr.2 _
    · rw [Function.comp_apply,flip_end,he',abs_of_nonpos h₁,Pi.neg_apply]
    · have hh : ((-n) ∘ flipPerm r) ∘ (flipPerm r).symm = -n := by funext i; simp
      rw [hh]
      obtain ⟨a,ha⟩ := hn
      refine ⟨⟨-a,by simpa using ha⟩,?_,by rw [he',abs_of_nonpos h₁,Pi.neg_apply],?_⟩
      · simpa [large] using hr
      · intro j
        simp [sum_neg_distrib,h j]

def chartAt (p R : ℕ) (X Y : α → ℤ) (e : ℕ) (a : Fin 4 × Normal) (t : α × Form) :
    Prop :=
  let n := a.2 ∘ (flipPerm a.1).symm
  Primitive n ∧ large n a.1 ∧ n a.1 = (e:ℤ) ∧ AtNormal p R X Y n t

def shellAt (p R : ℕ) (X Y : α → ℤ) (k : ℕ) (t : α × Form) : Prop :=
  ∃ e ∈ shell k, ∃ a ∈ (univ : Finset (Fin 4)) ×ˢ normalBox e, chartAt p R X Y e a t

lemma shell_at_count (hp : p.Prime) (hR : R ≤ dualRadius p)
    (hM : 6*R^3 ≤ p^4*M^6) (hk : k ∈ Icc 1 M)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, shellAt p R X Y k t) :
    S.card ≤ 324 * (532802*p) * 433^5 * M^11 := by
  obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
  let D := (532802*p)*(433^5*M^10)
  let N := D/k^10
  have hc : S.card ≤ (N * (108*k^9)) * (shell k).card := by
    apply witness_count S (shell k)
      (fun t e => ∃ a ∈ (univ : Finset (Fin 4)) ×ˢ normalBox e, chartAt p R X Y e a t)
      _ hS
    intro d hd U hU
    have hm : U.card ≤ N*((univ : Finset (Fin 4)) ×ˢ normalBox d).card := by
      apply witness_count U _ (fun t a => chartAt p R X Y d a t)
        _ (fun t ht => (hU t ht).2)
      intro a _ V hV
      by_cases hv : V.Nonempty
      · obtain ⟨v,hv⟩ := hv
        obtain ⟨hn,hr,he,_⟩ := (hV v hv).2
        have hs : V ⊆ S := fun t ht => (hU t (hV t ht).1).1
        apply (Nat.le_div_iff_mul_le (pow_pos hk₀ 10)).mpr
        exact high_normal_count hp hR hM hk₁ hd hn hr he V (flag_subset hi hs)
          (fun t ht => (hV t ht).2.2.2.2)
      · simp [not_nonempty_iff_eq_empty.mp hv]
    rw [card_product,card_univ,Fintype.card_fin] at hm
    have hd₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
    have hd₁ := (mem_Ioc.mp hd).2
    exact hm.trans (Nat.mul_le_mul_left _ (calc
      _ ≤ 4*(27*(k^3)^3) :=
        Nat.mul_le_mul_left _ ((normalBox_card hd₀).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd₁ _)))
      _ = _ := by ring))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hk₀ 10)
  calc
    _ ≤ N*(108*k^9)*(3*k^2)*k^10 := Nat.mul_le_mul_right _
      (hc.trans (Nat.mul_le_mul_left _ (shell_width hk₀)))
    _ = 324*(N*k^10)*k*k^10 := by ring
    _ ≤ 324*D*M*k^10 := by
      have hh : N*k^10 ≤ D := Nat.div_mul_le_self _ _
      gcongr
    _ = _ := by unfold D; ring

lemma high_in_shell (hp : p.Prime) {t : α × Form}
    (ht : Valid p (dualRadius p) X Y t) (hl : ¬Low (mat t.2)) :
    ∃ k ∈ Icc 1 (shellTop p), shellAt p (dualRadius p) X Y k t := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hz := ht.2.2.1
  obtain ⟨n,hn,hk⟩ := normal_exists hz hl
  obtain ⟨r,hr⟩ := exists_large (primitive_ne hn)
  let e := (n r).natAbs
  have he : 0 < e := Int.natAbs_pos.mpr hr.1
  have h₁ : e ≤ (shellTop p)^3 := by
    apply power_reflect (by decide : 0 < 2)
    rw [←pow_mul]
    exact Nat.le_of_mul_le_mul_left ((normal_range hz hl hn hk r).trans
      (shellTop_large hp)) (pow_pos hp.pos 4)
  obtain ⟨k,hk',hd⟩ := shell_cover he h₁
  obtain ⟨m,hm,h₀⟩ := normal_signed hn hr e rfl hk
  exact ⟨k,hk',e,hd,(r,m),mem_product.mpr ⟨mem_univ _,hm⟩,h₀.1,h₀.2.1,h₀.2.2.1,
    ht,hl,h₀.2.2.2⟩

def highConstant : ℕ := 324 * 532802 * 433^5 * 4096

theorem rank_three_global (hp : p.Prime)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p (dualRadius p) X Y t ∧ ¬Low (mat t.2)) :
    S.card ≤ highConstant * p^2 := by
  let M := shellTop p
  have h : S.card ≤ 324 * (532802*p) * 433^5 * M^11 * (Icc 1 M).card := by
    apply witness_count S (Icc 1 M) (fun t k => shellAt p (dualRadius p) X Y k t)
    · intro t ht
      exact high_in_shell hp (hS t ht).1 (hS t ht).2
    · intro k hk V hV
      exact shell_at_count hp le_rfl (shellTop_large hp) hk V
        (flag_subset hi (fun t ht => (hV t ht).1)) (fun t ht => (hV t ht).2)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  calc
    _ ≤ _ := h
    _ = 324 * (532802*p) * 433^5 * M^12 := by ring
    _ ≤ 324 * (532802*p) * 433^5 * (4096*p) := Nat.mul_le_mul_left _ (shellTop_small hp)
    _ = _ := by unfold highConstant; ring

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.rank_three_global
