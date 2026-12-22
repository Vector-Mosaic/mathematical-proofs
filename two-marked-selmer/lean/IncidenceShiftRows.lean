import IncidenceShiftAlgebra

/-! # Small integral row changes for the shifted Gram relations -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Pencil
open scoped Classical
noncomputable section
namespace Shift

abbrev Quad := Block × Block × Block × Block

def choose {A : Type} [Add A] (f : Fin 2 → A) (n : Fin 3) : A :=
  if n = 0 then f 0 else if n = 1 then f 1 else f 0 + f 1

def other (n : Fin 3) : Fin 3 := if n = 0 then 1 else 0

theorem choose_identify {A : Type} [AddCommGroup A] {f g : Fin 2 → A} {n : Fin 3}
    (h : choose f n = choose g n) (h' : choose f (other n) = choose g (other n)) :
    f = g := by
  fin_cases n <;> simp [choose,other] at h h'
  · funext i; fin_cases i <;> assumption
  · funext i; fin_cases i <;> assumption
  rw [h'] at h
  have he := add_left_cancel h
  funext i; fin_cases i <;> assumption

def row (B : Tensor) (j k l : Fin 4) (n m : Fin 3) : Block :=
  choose (sampleMatrix B j k l m) n

def rows (B : Tensor) (j k l : Fin 4) (n m : Fin 3) : Quad :=
  (row B j k l n m,row B j k l n (other m),
    row B j k l (other n) m,row B j k l (other n) (other m))

theorem row_bound {B : Tensor} {r : ℝ} (hb : ∀ u, |(B u:ℝ)| ≤ r)
    (j k l : Fin 4) (n m : Fin 3) : Bounded (4*r) (row B j k l n m) := by
  intro u v
  have h a := sampleBound hb j k l m a u v
  unfold row choose
  split
  · linarith [h 0, (abs_nonneg _).trans (h 0)]
  split
  · linarith [h 1, (abs_nonneg _).trans (h 1)]
  rw [Pi.add_apply,Pi.add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))

theorem rows_inj {i j k l : Fin 4} (hd : distinct i j k l) (n m : Fin 3) :
    Function.Injective (fun B => rows B j k l n m) := by
  intro B C e
  simp only [rows,Prod.mk.injEq] at e
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e
  have h := choose_identify h₁ h₃
  have h' := choose_identify h₂ h₄
  have he (a b : Fin 2) : rowMatrix B j k l b a = rowMatrix C j k l b a := by
    let f := fun b => rowMatrix B j k l b a
    let g := fun b => rowMatrix C j k l b a
    have hf : choose f m = choose g m := congrFun h a
    have hg : choose f (other m) = choose g (other m) := congrFun h' a
    exact congrFun (choose_identify hf hg) b
  funext s
  obtain ⟨a,rfl⟩ := index.surjective s
  have hA : update (update (update (fun _ => a i) j (a j)) k (a k)) l (a l) = a := by
    funext b
    by_cases e : b = i
    · subst b; simp [hd.1,hd.2.1,hd.2.2.1]
    have hb := mem_erase.mpr (show b ≠ i ∧ b ∈ univ from ⟨e,mem_univ _⟩)
    rw [erase_three hd] at hb
    simp only [mem_insert,mem_singleton] at hb
    obtain ⟨_,_,_,hjk,hjl,hkl⟩ := hd
    rcases hb with rfl|rfl|rfl
    · simp [hjk,hjl]
    · simp [hkl]
    · simp
  have ht := congrFun (congrFun (he (a i) (a j)) (a k)) (a l)
  unfold rowMatrix axisMatrix at ht
  rwa [hA] at ht

variable {p : ℕ} [Fact p.Prime]

theorem sample_ne (n : Fin 3) : sample p n ≠ sample p (other n) := by
  fin_cases n <;> simp [sample,other]

theorem row_eval {i j k l : Fin 4} (hd : distinct i j k l)
    (B : Tensor) (n m : Fin 3) (t : Flag p) :
    cell B i j t (sample p n) (sample p m) =
    bil (row B j k l n m) (vec t k) (vec t l) := by
  have h (b : Fin 2) : cell B i j t (point b) (sample p m) =
      bil (sampleMatrix B j k l m b) (vec t k) (vec t l) := by
    rw [← sampleEval (i:=j) (j:=i) (by unfold distinct at *; tauto)]
    unfold cell
    rw [Function.update_comm hd.1]
  unfold row choose
  split
  · next he => rw [he]; exact h 0
  split
  · next he => rw [he]; exact h 1
  have he := standard (B:=B) (update t j (sample p m)) i (sample p n)
  change cell B i j t (sample p n) (sample p m) =
    (line (sample p n) 0:ZMod p)*cell B i j t (point 0) (sample p m) +
    (line (sample p n) 1:ZMod p)*cell B i j t (point 1) (sample p m) at he
  rw [he,h,h]
  have hn : n = 2 := by omega
  simp [line,bil,sample,hn]
  ring

theorem transformed (M N : Block) (x y u v : Pencil.V p) :
    vol x y * vol u v * (Pencil.inner M N : ZMod p) =
      bil M x u * bil N y v + bil M y v * bil N x u -
      bil M x v * bil N y u - bil M y u * bil N x v := by
  unfold vol Pencil.inner bil
  push_cast
  ring

end Shift
end
end TwoMarked.Incidence.Chart
