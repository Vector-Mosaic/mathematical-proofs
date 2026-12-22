import IncidenceAlternatives

/-! Extract the small integral matrices from the usual tensor coordinates. -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {B : Tensor}

def axisMatrix (B : Tensor) (k l : Fin 4) (a : Corner) : Pencil.Mat :=
  fun i j => B (index (update (update a k i) l j))

def point (a : Fin 2) : Pt p := if a = 0 then some 0 else none

theorem vertex_update (a : Corner) (i : Fin 4) (k : Fin 2) :
    update (vertex (p := p) a) i (point k) = vertex (update a i k) := by
  funext j
  by_cases h : j = i
  · subst j; simp [vertex,point]
  simp [vertex,h]

theorem standard (t : Flag p) (i : Fin 4) (c : Pt p) :
    value B (update t i c) =
      (line c 0 : ZMod p) * value B (update t i (point 0)) +
      (line c 1 : ZMod p) * value B (update t i (point 1)) := by
  unfold value
  rw [lift_update,lift_update,lift_update,eval_update B (lift t) i (line c)]
  push_cast
  simp [line,point]

theorem matrix_eval (B : Tensor) {k l : Fin 4} (hkl : k ≠ l)
    (a : Corner) (x y : Pt p) :
    value B (update (update (vertex a) k x) l y) =
      Pencil.bil (axisMatrix B k l a) (Pencil.reduce (line x)) (Pencil.reduce (line y)) := by
  rw [standard _ l,Function.update_comm hkl, Function.update_comm hkl]
  rw [standard _ k,standard (update (vertex a) l (point 1)) k x]
  simp only [Function.update_comm hkl.symm,vertex_update,value,eval_vertex]
  unfold Pencil.bil Pencil.reduce axisMatrix
  ring

theorem cell_vertex {i j k l : Fin 4} (hd : distinct i j k l)
    (a : Corner) (t : Flag p) :
    cell B i j t (vertex a i) (vertex a j) =
      Pencil.bil (axisMatrix B k l a) (Pencil.reduce (lift t k)) (Pencil.reduce (lift t l)) := by
  have he : update (update t j (vertex (p := p) a j)) i (vertex a i) =
      update (update (vertex a) k (t k)) l (t l) := by
    funext m
    by_cases hmi : m = i
    · subst m; simp [hd.2.1,hd.2.2.1]
    have hm := mem_erase.mpr (show m ≠ i ∧ m ∈ univ from ⟨hmi,mem_univ _⟩)
    rw [erase_three hd] at hm
    simp only [mem_insert,mem_singleton] at hm
    obtain ⟨_,_,_,hjk,hjl,hkl⟩ := hd
    rcases hm with rfl|rfl|rfl
    · simp [hmi,hjk,hjl]
    · simp [hmi,hjk.symm,hkl]
    · simp [hmi,hjl.symm]
  rw [cell,he,matrix_eval B hd.2.2.2.2.2]
  rfl

open Pencil in
theorem bilateral {x y u v : V p} (h : Pencil.wedge x y ≠ 0) (h' : Pencil.wedge u v ≠ 0)
    {M N : Pencil.Mat} {q r : ZMod p}
    (A : q*bil M x u = r*bil N x u) (B : q*bil M x v = r*bil N x v)
    (C : q*bil M y u = r*bil N y u) (D : q*bil M y v = r*bil N y v) (i j : Fin 2) :
    q*M i j = r*N i j := by
  have hi : i = 0 ∨ i = 1 := by decide +revert
  have hj : j = 0 ∨ j = 1 := by decide +revert
  apply mul_left_cancel₀ (mul_ne_zero h h')
  unfold Pencil.wedge
  unfold bil at A B C D
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · linear_combination y 1*v 1*A - y 1*u 1*B - x 1*v 1*C + x 1*u 1*D
  · linear_combination -y 1*v 0*A + y 1*u 0*B + x 1*v 0*C - x 1*u 0*D
  · linear_combination -y 0*v 1*A + y 0*u 1*B + x 0*v 1*C - x 0*u 1*D
  · linear_combination y 0*v 0*A - y 0*u 0*B - x 0*v 0*C + x 0*u 0*D

theorem proportional_minor {k l : Fin 4} (hkl : k ≠ l)
    {q : ZMod p} (hq : q ≠ 0) (f : Corner → ZMod p) (M : Pencil.Mat)
    (h : ∀ a i j, q * axisMatrix B k l a i j = f a * M i j)
    (a b : Corner) :
    (B (index a) : ZMod p) * B (index b) =
      (B (index (join a b {k,l})) : ZMod p) * B (index (join b a {k,l})) := by
  have he (u v : Corner) : q * B (index (join u v {k,l})) = f v * M (u k) (u l) := by
    have he' : join u v {k,l} = update (update v k (u k)) l (u l) := by
      funext i
      by_cases hi : i = k
      · subst i; simp [join,hkl]
      by_cases hi' : i = l
      · subst i; simp [join]
      simp [join,hi,hi']
    rw [he']
    exact h _ _ _
  have hh (u : Corner) : q * B (index u) = f u * M (u k) (u l) := by
    simpa [axisMatrix] using h u (u k) (u l)
  apply mul_left_cancel₀ (mul_ne_zero hq hq)
  rw [mul_mul_mul_comm,mul_mul_mul_comm q q (B _ : ZMod p) (B _ : ZMod p),hh,hh,he,he]
  ring

theorem fit_vertex {i j : Fin 4} (hij : i ≠ j) (a b : Fin 2) :
    ∃ t : Corner, vertex (p:=p) t i = point a ∧ vertex (p:=p) t j = point b := by
  refine ⟨update (fun _ => b) i a,?_,?_⟩
  · simp [vertex,point]
  · simp [vertex,point,hij.symm]

theorem cell_nonzero {i j : Fin 4} (hij : i ≠ j) (t : Flag p)
    (h : value B t ≠ 0) : ∃ a : Corner, cell B i j t (vertex a i) (vertex a j) ≠ 0 := by
  by_contra! hn
  have h₁ (a b : Fin 2) : cell B i j t (point a) (point b) = 0 := by
    obtain ⟨u,hu,hv⟩ := fit_vertex (p:=p) hij a b
    rw [← hu,← hv,hn]
  have h₂ (b : Fin 2) : value B (update t j (point b)) = 0 := by
    have he := standard (B:=B) (update t j (point b)) i (t i)
    have ht : update (update t j (point b)) i (t i) = update t j (point b) := by
      rw [← update_of_ne hij (point b) t,update_eq_self]
    rw [ht] at he
    unfold cell at h₁
    rw [he,h₁,h₁]
    ring
  have he := standard (B:=B) t j (t j)
  rw [update_eq_self,h₂,h₂,mul_zero,mul_zero,add_zero] at he
  exact h he
end
end TwoMarked.Incidence.Chart
