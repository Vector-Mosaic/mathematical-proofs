import BidegreeHyperplane

/-!
# Flags in a primitive hyperplane
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

theorem bilinear_count {K α : Type} [Field K] [Fintype K] (a b c d : K)
    (hn : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) (P : Finset α) (X Y : α → K)
    (hi : Set.InjOn (fun t => (X t,Y t)) ↑P)
    (h : ∀ t ∈ P, a + c*X t + (b + d*X t) * Y t = 0) :
    P.card ≤ 2*Fintype.card K := by
  let f (t : α) := b + d*X t = 0
  have hu : (P.filter (fun t => ¬f t)).card ≤ Fintype.card K := by
    apply card_le_card_of_injOn (t:=univ) X (fun _ _ => mem_univ _)
    intro t ht r hr he
    obtain ⟨ht',hnt⟩ := mem_filter.mp ht
    obtain ⟨hr',_⟩ := mem_filter.mp hr
    apply hi ht' hr'
    refine Prod.ext he ?_
    have hh := h r hr'
    rw [← he] at hh
    apply mul_left_cancel₀ (show b+d*X t ≠ 0 from hnt)
    linear_combination h t ht' - hh
  have hv : (P.filter f).card ≤ Fintype.card K := by
    apply card_le_card_of_injOn (t:=univ) Y (fun _ _ => mem_univ _)
    intro t ht r hr he
    obtain ⟨ht',hnt⟩ := mem_filter.mp ht
    obtain ⟨hr',hnr⟩ := mem_filter.mp hr
    apply hi ht' hr'
    refine Prod.ext ?_ he
    change b + d*X t = 0 at hnt
    change b + d*X r = 0 at hnr
    have ht'' := h t ht'
    have hr'' := h r hr'
    rw [hnt,zero_mul,add_zero] at ht''
    rw [hnr,zero_mul,add_zero] at hr''
    by_contra hne
    have hd : d = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
      linear_combination hnt - hnr
    have hc : c = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
      linear_combination ht'' - hr''
    exact hn ⟨by simpa [hc] using ht'',by simpa [hd] using hnt,hc,hd⟩
  rw [← card_filter_add_card_filter_not f,two_mul]
  exact Nat.add_le_add hv hu

variable {α : Type} {p R : ℕ} {X Y : α → ℤ} {n : Normal}

theorem hyper_flags (hp : p.Prime) (hR : R ≤ dualRadius p) (hn : Primitive n)
    (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Valid p R X Y t ∧ Kills n (mat t.2)) :
    (S.image Prod.fst).card ≤ 2*p := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hnon : ¬((n 0:ZMod p) = 0 ∧ (n 1:ZMod p) = 0 ∧ (n 2:ZMod p) = 0 ∧
      (n 3:ZMod p) = 0) := by
    rintro ⟨h₀,h₁,h₂,h₃⟩
    obtain ⟨a,ha⟩ := hn
    rw [Fin.sum_univ_four] at ha
    have hh := congrArg (fun u : ℤ => (u:ZMod p)) ha
    simp [h₀,h₁,h₂,h₃] at hh
  rw [← ZMod.card p]
  apply bilinear_count _ _ _ _ hnon _ (fun j => (X j:ZMod p)) (fun j => (Y j:ZMod p)) hi
  intro j hj
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨_,_,hz,hne⟩,hk⟩ := hS t ht
  have hh := line_in_image hp (by have := radius_small hp.pos; omega) hz hne hk
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,contract,line_eq,Fin.sum_univ_four] at hh
  simp at hh
  linear_combination hh

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.hyper_flags
