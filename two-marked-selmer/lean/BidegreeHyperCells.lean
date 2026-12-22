import BidegreeHyperFlags

/-!
# Rank descent in a cell

An anchor for each flag accounts for O(p) elements. Every remaining
difference lies in the same hyperplane and has rank two, whence the
fixed-normal estimate applies to all differences at once.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

variable {α : Type} {p R T e : ℕ} {X Y : α → ℤ} {n : Normal} {r : Fin 4}

lemma anchored_count (S : Finset (α × Form)) (m : ℕ)
    (h : ∀ f : α → Form, (∀ j ∈ S.image Prod.fst, (j,f j) ∈ S) →
      ∀ H : Finset (α × Form), (∀ u ∈ H, u.2 ≠ 0 ∧ (u.1,u.2 + f u.1) ∈ S) →
      H.card ≤ m) :
    S.card ≤ (S.image Prod.fst).card + m := by
  have hh : ∀ j ∈ S.image Prod.fst, ∃ z, (j,z) ∈ S := by
    intro j hj
    obtain ⟨⟨t,z⟩,ht,rfl⟩ := mem_image.mp hj
    exact ⟨z,ht⟩
  choose! f hf using hh
  let b (t : α × Form) := t.2 = f t.1
  rw [← card_filter_add_card_filter_not b]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst (fun t ht => mem_image_of_mem _ (mem_filter.mp ht).1)
    intro t ht u hu he
    exact Prod.ext he ((mem_filter.mp ht).2.trans
      ((congrArg f he).trans (mem_filter.mp hu).2.symm))
  · let g (t : α × Form) := (t.1,t.2-f t.1)
    have hg : Function.Injective g := by
      rintro ⟨a,z⟩ ⟨c,v⟩ h
      simp [g] at h
      obtain ⟨rfl,he⟩ := h
      exact Prod.ext rfl (sub_left_inj.mp he)
    rw [← card_image_of_injective _ hg]
    apply h f hf
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hn⟩ := mem_filter.mp hu
    exact ⟨sub_ne_zero.mpr hn, by simpa [g]⟩

theorem hyper_cell_count [NeZero e] (hp : p.Prime) (hR : R ≤ dualRadius p)
    (hn : Primitive n) (hr : large n r) (he : n r = (e:ℤ))
    (hT : 27*T ≤ dualRadius p) (h₃ : 6*(27*T)^3 < p^4*e^2)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p R X Y t ∧ Kills n (mat t.2))
    (hc : ∀ t ∈ S, ∀ u ∈ S, hyperCode R T r t.2 = hyperCode R T r u.2) :
    S.card ≤ 532802*p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hf := hyper_flags hp hR hn S hi hS
  refine (anchored_count S (532800*p) ?_).trans (by omega)
  intro f hrep H hh
  have hj : FlagInj p X Y H := by
    apply Set.InjOn.mono _ hi
    intro i he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨_,(hh t ht).2,rfl⟩
  have he' : n (flipPerm r 3) = (e:ℤ) := by rw [flip_end,he]
  apply rank_two_fixed hp hT (by omega : (27*T)^3 ≤ p^4*e^2) hn (flipPerm r) he' H hj
  intro t ht
  obtain ⟨hnt,hs⟩ := hh t ht
  have hr' := hrep t.1 (mem_image.mpr ⟨_,hs,rfl⟩)
  obtain ⟨⟨hx,hy,hz,_⟩,h₁⟩ := hS _ hs
  obtain ⟨⟨_,_,hv,_⟩,h₂⟩ := hS _ hr'
  have h₀ := hyperCode_close hr hz hv h₁ h₂ (hc _ hs _ hr')
  have hk := kills_sub h₁ h₂
  change t.2 + f t.1 - f t.1 ∈ shortDual p (X t.1) (Y t.1) (27*T) at h₀
  change Kills n (mat (t.2+f t.1-f t.1)) at hk
  rw [add_sub_cancel_right] at h₀ hk
  refine ⟨⟨hx,hy,h₀,hnt⟩,?_,hk⟩
  by_contra hl
  have h₄ := normal_range h₀ hl hn hk r
  rw [he,Int.natAbs_natCast] at h₄
  exact h₃.not_ge h₄

end TwoMarked.Bidegree
