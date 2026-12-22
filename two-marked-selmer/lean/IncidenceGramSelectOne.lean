import IncidenceGramSelectTwo
import TransferencePencilTotal

/-! # Rank one and the integral row tests -/

noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.Incidence.Gram

def block (X : IMat) (i : Fin 4) : Pencil.Block := fun a b => X i (Orbit.coord (a,b))
def rows (X : IMat) := (block X 0,block X 1,block X 2,block X 3)

lemma bounded_block {X : IMat} {r : ℝ} (hx : InBox r X) (i : Fin 4) :
    Pencil.Bounded r (block X i) := fun _ _ => hx i _

lemma inner_block (X : IMat) (i j : Fin 4) :
    Pencil.inner (block X i) (block X j) = dot (X i) (X j) := by
  simp [Pencil.inner,block,Orbit.coord,dot]
  ring

lemma det_block (X : IMat) (i : Fin 4) :
    2 * Pencil.det (block X i) = dot (X i) (X i) := by
  simp [Pencil.det,block,Orbit.coord,dot]
  ring

lemma rows_inj : Function.Injective rows := by
  intro X Y he
  simp only [rows,Prod.mk.injEq] at he
  have h (i : Fin 4) : block X i = block Y i := by
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2.1
    · exact he.2.2.2
  ext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := Orbit.coord.surjective j
  exact congrFun (congrFun (h i) a) b

def Diagonal (X : IMat) : Prop := dot (X 0) (X 0) ≠ 0
def Isotropic (X : IMat) : Prop := ∀ i, dot (X i) (X i) = 0

lemma choice_diag (X : IMat) (h : ¬ Isotropic X) : ∃ c, Diagonal (changeRows c * X) := by
  unfold Isotropic at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have choose_row (i : Fin 4) : ∃ c, (changeRows c * X) 0 = X i := by
    fin_cases i
    · refine ⟨(0,0),?_⟩
      funext j
      simp [changeRows,inside,plane,Matrix.mul_apply, Fin.sum_univ_succ]
    · refine ⟨(0,1),?_⟩
      funext j
      simp [changeRows,inside,plane,Matrix.mul_apply, Fin.sum_univ_succ]
    · refine ⟨(1,0),?_⟩
      funext j
      simp [changeRows,inside,plane,Matrix.mul_apply, Fin.sum_univ_succ]
    · refine ⟨(1,1),?_⟩
      funext j
      simp [changeRows,inside,plane,Matrix.mul_apply, Fin.sum_univ_succ]
  obtain ⟨c,hc⟩ := choose_row i
  exact ⟨c,by unfold Diagonal; rw [hc]; exact hi⟩

private lemma corrected {a b c d e f g h i j : ℤ} {l : Kbar}
    (ha : a ≠ 0) (hl : l ≠ 0)
    (h₁ : (a:Kbar)*e = b^2) (h₂ : (a:Kbar)*h = c^2)
    (h₃ : (a:Kbar)*(f+l) = b*(c:Kbar))
    (h₄ : (a:Kbar)*g = b*(d-l)) (h₅ : (a:Kbar)*i = c*(d-l))
    (h₆ : (a:Kbar)*j = (d-l)^2) :
    let s := b*c-a*f
    let t := a*d-s
    s ≠ 0 ∧ a*e = b^2 ∧ a*h = c^2 ∧
      a^2*g = b*t ∧ a^2*i = c*t ∧ a^3*j = t^2 := by
  intro s t
  have hs : (s:Kbar) = a*l := by unfold s; push_cast; linear_combination -h₃
  have ht : (t:Kbar) = a * (d-l) := by unfold t; push_cast; rw [hs]; ring
  refine ⟨?_,by exact_mod_cast h₁,by exact_mod_cast h₂,?_,?_,?_⟩
  · exact_mod_cast (show (s:Kbar) ≠ 0 by rw [hs]; exact mul_ne_zero (by exact_mod_cast ha) hl)
  · apply Int.cast_injective (α := Kbar)
    push_cast
    rw [ht]
    linear_combination a * h₄
  · apply Int.cast_injective (α := Kbar)
    push_cast
    rw [ht]
    linear_combination a * h₅
  · apply Int.cast_injective (α := Kbar)
    push_cast
    rw [ht]
    linear_combination a^2 * h₆

lemma has_defect (X : IMat) (hr : RankLe 1 X) (ha : Diagonal X) :
    Pencil.Defect (block X 0) (block X 1) (block X 2) (block X 3) := by
  obtain ⟨l,hl,hm⟩ := hr
  have h (i j : Fin 4) := sub_eq_zero.mp (minor_zero _ hm 0 i 0 j)
  simp only [shift_entry] at h
  have h1 := h 1 1
  have h2 := h 2 2
  have h3 := h 1 2
  have h4 := h 1 3
  have h5 := h 2 3
  have h6 := h 3 3
  simp only [Orbit.J, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    of_apply] at h1 h2 h3 h4 h5 h6
  simp [dot_comm (X 1) (X 0),dot_comm (X 2) (X 0),dot_comm (X 3) (X 0),
    ← sq, mul_comm (dot (X 0) (X 2) : Kbar)] at h1 h2 h3 h4 h5 h6
  simp only [Pencil.Defect,inner_block]
  refine ⟨ha,?_⟩
  apply corrected ha hl
  · exact h1
  · exact h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6

end TwoMarked.Incidence.Gram
