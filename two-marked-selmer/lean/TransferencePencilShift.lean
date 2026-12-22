import TransferencePencilThird
import TransferencePencilDefect

/-! # A shifted Gram matrix of rank one gives the two pencil tests -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

def project (u v : Block) := inner u u • v - inner u v • u

def correction (u v w : Block) := inner u v * inner u w - inner u u * inner v w

variable {u v w z : Block}

theorem project_dot (u v z : Block) :
    inner (project u v) z = inner u u * inner v z - inner u v * inner u z := by
  rw [inner_symm,project,inner_sub,inner_smul,inner_smul,inner_symm z u,inner_symm z v]

theorem orthogonal (u v : Block) : inner (project u v) u = 0 := by
  rw [project_dot,inner_symm v u]
  ring

theorem project_pair (u v w : Block) :
    inner (project u v) (project u w) = -(inner u u) * correction u v w := by
  calc
    _ = inner u u * inner (project u v) w - inner u w * inner (project u v) u := by
      conv => lhs; arg 2; unfold project
      rw [inner_sub,inner_smul,inner_smul]
    _ = _ := by rw [orthogonal,project_dot,correction]; ring


theorem scaled_pivot {u : Block} {a : ℤ} :
    inner (a • u) (a • u) = a^2 * inner u u := by
  rw [inner_smul,inner_symm (a • u) u,inner_smul]
  ring

theorem Defect.frame (h : Defect u v w z) :
    Frame (inner u u • u) (project u v) (project u w) := by
  obtain ⟨ha,hs,hv,hw,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [scaled_pivot]
    exact mul_ne_zero (pow_ne_zero _ ha) ha
  · rw [inner_smul,orthogonal,mul_zero]
  · rw [inner_smul,orthogonal,mul_zero]
  · rw [project_pair,correction,hv,sq,sub_self,mul_zero]
  · rw [project_pair,correction,hw,sq,sub_self,mul_zero]
  · rw [project_pair]
    exact mul_ne_zero (neg_ne_zero.mpr ha) hs

theorem Defect.repeated (h : Defect u v w z) : Repeated u v := by
  obtain ⟨ha,hs,hv,_⟩ := h
  refine ⟨fun he => ha (by rw [inner_self,he,mul_zero]),?_,?_⟩
  · rw [← hv,inner_self,inner_self]
    ring
  intro a b hb hh
  have h₁ := congrArg (inner (project u w)) hh
  rw [inner_add,inner_zero,inner_smul,inner_smul,orthogonal,mul_zero,zero_add,
    project_dot,inner_symm w v] at h₁
  apply hs
  linear_combination -(mul_eq_zero.mp h₁ |>.resolve_left hb)

theorem project_z {s : ℤ}
    (h : inner u u ^ 2 * inner v z = inner u v * (inner u u * inner u z - s)) :
    inner u u * inner (project u v) z = -(inner u v) * s := by
  rw [project_dot]
  linear_combination h

theorem Defect.linear_z {z' : Block} (h : Defect u v w z) (h' : Defect u v w z') :
    inner (project u v) z = inner (project u v) z' ∧
    inner (project u w) z = inner (project u w) z' := by
  obtain ⟨ha,_,_,_,hv,hw,_⟩ := h
  obtain ⟨_,_,_,_,hv',hw',_⟩ := h'
  exact ⟨mul_left_cancel₀ ha ((project_z hv).trans (project_z hv').symm),
    mul_left_cancel₀ ha ((project_z hw).trans (project_z hw').symm)⟩

theorem Defect.eq_quad (h : Defect u v w z) :
    quad (inner u u • u) (correction u v w) z = 0 := by
  obtain ⟨_,_,_,_,_,_,hz⟩ := h
  rw [quad,scaled_pivot,inner_symm (_ • u) z,inner_smul,inner_symm z u,correction]
  linear_combination hz

theorem fourth_card {r : ℝ} (hr : 1 ≤ r) (S : Finset Block)
    (hb : ∀ x ∈ S, Bounded r x) (hx : ∀ x ∈ S, Defect u v w x) :
    (S.card : ℝ) ≤ 6*r := by
  rcases S.eq_empty_or_nonempty with h|⟨x,h⟩
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  exact (hx x h).frame.bound hr S hb (fun y hy => (hx y hy).eq_quad)
    (fun y hy z hz => (hx y hy).linear_z (hx z hz))

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.fourth_card
