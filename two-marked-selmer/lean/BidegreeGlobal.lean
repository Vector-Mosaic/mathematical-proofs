import BidegreeIncidence

/-!
# A quartic bound for integral Plücker arrays by short normals
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

theorem witness_count {α β : Type} (S : Finset α) (T : Finset β) (f : α → β → Prop)
    (N : ℕ) (h : ∀ x ∈ S, ∃ y ∈ T, f x y)
    (hN : ∀ y ∈ T, ∀ A : Finset α, (∀ x ∈ A, x ∈ S ∧ f x y) → A.card ≤ N) :
    S.card ≤ N * T.card := by
  have hh : S ⊆ T.biUnion (fun y => S.filter (fun x => f x y)) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,hxy⟩⟩
  calc
    _ ≤ ∑ y ∈ T, (S.filter (fun x => f x y)).card := (card_le_card hh).trans card_biUnion_le
    _ ≤ ∑ _ ∈ T, N := sum_le_sum fun y hy => hN y hy _ (fun _ hx => mem_filter.mp hx)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

def normalBox (e : ℕ) : Finset Normal :=
  (Fintype.piFinset fun _ : Fin 3 => Icc (-(e:ℤ)) e).image
    (fun t => ![t 0,t 1,t 2,(e:ℤ)])

variable {e B : ℕ} {n : Normal}

lemma normalBox_mem (h : ∀ i, |n i| ≤ (e:ℤ)) (he : n 3 = (e:ℤ)) :
    n ∈ normalBox e := by
  refine mem_image.mpr ⟨front n, Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    -- each front coordinate is inherited
    rw [mem_Icc]
    fin_cases i
    · exact abs_le.mp (h 0)
    · exact abs_le.mp (h 1)
    · exact abs_le.mp (h 2)
  · funext i
    fin_cases i <;> simp [front,he]

lemma normalBox_card (he : 0 < e) : (normalBox e).card ≤ 27 * e^3 := by
  refine card_image_le.trans ?_
  simp [Fintype.card_piFinset, Int.card_Icc]
  calc
    _ ≤ (3*e)^3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

lemma chart_count (he : 0 < e) (hB : 0 < B)
    (S : Finset Array4) (hS : ∀ w ∈ S, Skew w ∧ SizeAtMost w B ∧
      ∃ n ∈ normalBox e, Primitive n ∧ Orth w n) :
    S.card ≤ 27*e * (9*B*e^2 + 216*B^3) := by
  let : NeZero e := ⟨he.ne'⟩
  let N := (9*B*e^2 + 216*B^3)/e^2
  have ht : S.card ≤ N * (normalBox e).card := by
    apply witness_count S (normalBox e) (fun w n => Primitive n ∧ Orth w n) _
      (fun w hw => (hS w hw).2.2)
    intro n hn A hA
    by_cases ha : A.Nonempty
    · obtain ⟨a,ha⟩ := ha
      have hp := (hA a ha).2.1
      have hne : n 3 = (e:ℤ) := by
        obtain ⟨t,_,rfl⟩ := mem_image.mp hn
        rfl
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < e^2)).mpr
      apply fixed_normal hB hp hne
      intro w hw
      obtain ⟨hs,_,ho⟩ := hA w hw
      exact ⟨(hS w hs).1,ho,(hS w hs).2.1⟩
    · simp [not_nonempty_iff_eq_empty.mp ha]
  calc
    _ ≤ N * (27 * e^3) := ht.trans (Nat.mul_le_mul_left _ (normalBox_card he))
    _ = 27*e * (e^2 * N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

lemma oriented_normal {w : Array4} (hp : Primitive n)
    (hb : ∀ i, |n i| ≤ (B:ℤ)) (ho : Orth w n) :
    ∃ d ∈ Icc 1 B, ∃ σ : Perm4, ∃ m ∈ normalBox d, Primitive m ∧ Orth (permute σ w) m := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun j => |n j|) univ_nonempty
  have hmax (j : Fin 4) : |n j| ≤ |n i| := hm j (mem_univ _)
  have hi : n i ≠ 0 := by
    intro hi
    have hn (j : Fin 4) : n j = 0 := by
      have := hmax j
      rwa [hi,abs_zero,abs_nonpos_iff] at this
    simp [hn] at ha
  let σ := Equiv.swap 3 i
  let d := (n i).natAbs
  have he : (d:ℤ) = |n i| := Int.natCast_natAbs _
  have h₁ : 1 ≤ d := by have := Int.one_le_abs hi; omega
  have h₂ : d ≤ B := by have := hb i; omega
  have h₃ : ∑ j, (n ∘ σ) j * (a ∘ σ) j = 1 :=
    (Equiv.sum_comp σ (fun r => n r * a r)).trans ha
  refine ⟨d,mem_Icc.mpr ⟨h₁,h₂⟩,σ,?_⟩
  rcases le_total 0 (n i) with h | h
  · refine ⟨n ∘ σ,normalBox_mem ?_ ?_,⟨a ∘ σ,h₃⟩,permute_orth σ ho⟩
    · intro j
      rw [he]
      exact hmax _
    · rw [Function.comp_apply,he,abs_of_nonneg h]
      simp [σ]
  · refine ⟨-(n ∘ σ),normalBox_mem ?_ ?_,⟨-(a ∘ σ),?_⟩,neg_orth (permute_orth σ ho)⟩
    · intro j
      rw [he,Pi.neg_apply,abs_neg]
      exact hmax _
    · rw [Pi.neg_apply, Function.comp_apply,he,abs_of_nonpos h]
      simp [σ]
    · simpa using h₃

def planeSize (w : Array4) (B : ℕ) : Prop :=
  Skew w ∧ Plucker w ∧ SizeAtMost w B ∧ ∃ i j, w i j ≠ 0

theorem global_planes (hB : 0 < B) (S : Finset Array4)
    (hS : ∀ w ∈ S, planeSize w B) :
    S.card ≤ 653184 * B^4 := by
  let D := 2*B.sqrt
  let T := (Icc 1 D) ×ˢ (univ : Finset Perm4)
  let N := 27*D * (9*B*D^2 + 216*B^3)
  have hc : S.card ≤ N * T.card := by
    apply witness_count S T (fun w t => ∃ m ∈ normalBox t.1,
      Primitive m ∧ Orth (permute t.2 w) m)
    · intro w hw
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hS w hw
      obtain ⟨n,hp,hb,ho⟩ := small_primitive_normal h₁ h₂ h₃ h₄
      obtain ⟨d,hd,σ,hs⟩ := oriented_normal (B:=D) hp (by simpa [D] using hb) ho
      exact ⟨(d,σ),mem_product.mpr ⟨hd,mem_univ _⟩,hs⟩
    · rintro ⟨d,σ⟩ ht A hA
      obtain ⟨hd,hle⟩ : 1 ≤ d ∧ d ≤ D := mem_Icc.mp (mem_product.mp ht).1
      rw [← card_image_of_injective A (permute_inj σ)]
      refine (chart_count hd hB _ ?_).trans (by unfold N; gcongr)
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨h,hv⟩ := hA w hw
      obtain ⟨h₁,_,h₂,_⟩ := hS w h
      exact ⟨fun i j => h₁ (σ i) (σ j),fun i j => h₂ (σ i) (σ j),hv⟩
  have ht : T.card = D*24 := by
    rw [card_product,Nat.card_Icc,card_univ,Fintype.card_perm,Fintype.card_fin]
    simp [Nat.factorial]
  rw [ht] at hc
  have hd : D^2 ≤ 4*B := by unfold D; nlinarith [Nat.sqrt_le B]
  have h₂ : 9*B*D^2 ≤ 36*B^3 := by
    calc
      _ ≤ 9*B*(4*B) := Nat.mul_le_mul_left _ hd
      _ = 36*B^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by decide))
  calc
    _ ≤ N * (D*24) := hc
    _ = 648 * D^2 * (9*B*D^2 + 216*B^3) := by unfold N; ring
    _ ≤ 648 * (4*B) * (36*B^3 + 216*B^3) := by gcongr
    _ = _ := by ring

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.fixed_normal
#print axioms TwoMarked.Bidegree.global_planes
