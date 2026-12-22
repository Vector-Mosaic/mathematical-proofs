import IncidenceGrid
import TransferenceEndpoint
import Incidence

/-! The elementary grid estimate for the actual projective flag lattice. -/
namespace TwoMarked.Incidence
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ}

theorem eval_update (B : Tensor) (y : Inputs) (i : Fin 4) (a : Row) :
    eval B (update y i a) =
      a 0 * eval B (update y i ![1,0]) + a 1 * eval B (update y i ![0,1]) := by
  unfold eval
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hp (b : Row) :
      (∏ k, update y i b k (j k)) = b (j i) * ∏ k ∈ univ.erase i, y k (j k) := by
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    apply prod_congr rfl
    intro k hk
    rw [update_of_ne (mem_erase.mp hk).1]
  rw [hp,hp,hp]
  generalize hh : j i = k
  fin_cases k <;> simp <;> ring

def zeroFlag (B : Tensor) (x : Flag p) : Prop := (p : ℤ) ∣ eval B (lift x)

theorem lift_update (x : Flag p) (i : Fin 4) (a : Option (ZMod p)) :
    lift (update x i a) = update (lift x) i (line a) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [lift_line,update_self,update_self]
  · rw [lift_line,update_of_ne h,update_of_ne h,lift_line]

theorem update_chart [Fact p.Prime] (B : Tensor) (x : Flag p) (i : Fin 4)
    (a : Option (ZMod p)) :
    zeroFlag B (update x i a) ↔
      let u := (eval B (update (lift x) i ![1,0]) : ZMod p)
      let v := (eval B (update (lift x) i ![0,1]) : ZMod p)
      match a with
      | none => v = 0
      | some z => u + z*v = 0 := by
  unfold zeroFlag
  rw [lift_update,eval_update, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases a <;> simp [line]

theorem chart_two [Fact p.Prime] (B : Tensor) :
    Grid.LinearLines (zeroFlag (p := p) B) := by
  intro x i a b hab ha hb c
  rw [update_chart] at ha hb ⊢
  cases a <;> cases b <;> simp only [ne_eq,Option.some.injEq] at hab ha hb
  · exact (hab trivial).elim
  · rw [ha,mul_zero,add_zero] at hb
    cases c <;> simp [ha,hb]
  · rw [hb,mul_zero,add_zero] at ha
    cases c <;> simp [ha,hb]
  · rename_i a b
    have h := sub_eq_zero.mpr (ha.trans hb.symm)
    rw [add_sub_add_left_eq_sub,← sub_mul] at h
    have hv := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
    rw [hv,mul_zero,add_zero] at ha
    cases c <;> simp [ha,hv]

theorem singular_iff [Fact p.Prime] (B : Tensor) (x : Flag p) :
    B ∈ A x ↔ x ∈ Grid.singular (zeroFlag B) := by
  rw [mem_A,Grid.singular,mem_filter]
  simp only [mem_univ,true_and]
  have halt (i : Fin 4) : ∃ a : Option (ZMod p), a ≠ x i ∧
      eval B (tangent x i) = eval B (lift (update x i a)) := by
    cases e : x i with
    | none => exact ⟨some 0,by simp,by rw [lift_update]; simp [tangent,alt,line,e]⟩
    | some a => exact ⟨none,by simp,by rw [lift_update]; simp [tangent,alt,line,e]⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,fun i => ?_⟩
    obtain ⟨a,ha,he⟩ := halt i
    apply chart_two B x i a (x i) ha
    · unfold zeroFlag
      rw [← he]
      exact h₂ i
    · rw [update_eq_self]
      exact h₁
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,fun i => ?_⟩
    obtain ⟨a,_,he⟩ := halt i
    rw [he]
    exact h₂ i a

def vertex (a : Fin 4 → Fin 2) : Flag p := fun i => if a i = 0 then some 0 else none

theorem eval_vertex (B : Tensor) (a : Fin 4 → Fin 2) :
    eval B (lift (vertex (p := p) a)) = B (index a) := by
  have h (i : Fin 4) (j : Fin 2) :
      lift (vertex (p := p) a) i j = if a i = j then 1 else 0 := by
    simp only [vertex,lift]
    generalize he : a i = k
    fin_cases k <;> fin_cases j <;> simp
  unfold eval
  rw [sum_eq_single a]
  · simp [h]
  · intro b _ he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [prod_eq_zero (mem_univ i) (by rw [h,ite_eq_right hi.symm]),mul_zero]
  · simp

/-- Elementary replacement for the O(p²) bound on flags on components.
All singular flags are included, even when the locus is reducible. -/
theorem flags_bound [Fact p.Prime] (B : Tensor) (X : Finset (Flag p))
    (hne : ∃ i, ¬ (p : ℤ) ∣ B i) :
    count X B ≤ 6 * (p+1)^2 := by
  obtain ⟨j,hj⟩ := hne
  obtain ⟨a,rfl⟩ := index.surjective j
  have hv : ¬ zeroFlag B (vertex (p := p) a) := by
    unfold zeroFlag
    rw [eval_vertex]
    exact hj
  have hb := Grid.four (chart_two B) _ hv
  rw [Fintype.card_option,ZMod.card] at hb
  refine le_trans (card_le_card ?_) hb
  intro x hx
  exact (singular_iff B x).mp (mem_filter.mp hx).2

end
end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.flags_bound

