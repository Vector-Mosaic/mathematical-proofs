import IncidenceShiftCorners

/-! # Choosing among finitely many integral changes of coordinates -/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section
namespace Shift

abbrev SlotOrder := {a : Fin 4 × Fin 4 × Fin 4 × Fin 4 //
  distinct a.1 a.2.1 a.2.2.1 a.2.2.2}
abbrev Step := SlotOrder × Fin 3 × Fin 3

def blocks (s : Step) (B : Tensor) : Quad :=
  rows B s.1.val.2.1 s.1.val.2.2.1 s.1.val.2.2.2 s.2.1 s.2.2

theorem blocks_inj (s : Step) : Function.Injective (blocks s) :=
  rows_inj s.1.property s.2.1 s.2.2

theorem blocks_bound (s : Step) {B : Tensor} {r : ℝ} (hb : ∀ u, |(B u:ℝ)| ≤ r) :
    let q := blocks s B
    Pencil.Bounded (4*r) q.1 ∧ Pencil.Bounded (4*r) q.2.1 ∧
    Pencil.Bounded (4*r) q.2.2.1 ∧ Pencil.Bounded (4*r) q.2.2.2 := by
  dsimp only [blocks,rows]
  exact ⟨row_bound hb _ _ _ _ _,row_bound hb _ _ _ _ _,
    row_bound hb _ _ _ _ _,row_bound hb _ _ _ _ _⟩

variable {p : ℕ} [Fact p.Prime] {x y : Flag p} {B : Tensor}

theorem select (hx : B ∈ A x) (hy : B ∈ A y) (h : fullCase B x y)
    (h₂ : (2:ZMod p) ≠ 0) : Split B x y ∨ ∃ s : Step, reduced p (blocks s B) := by
  obtain ⟨ho,_,⟨i,j,k,l,hd,he⟩,hg⟩ := h
  have hG := hg i j k l hd
  by_cases ha : edge B x y i k * edge B x y i l ≠ 0
  · obtain ⟨n,m,hm⟩ := find_rows hx hy ho hd h₂ he ha hG
    exact .inr ⟨(⟨(i,j,k,l),hd⟩,n,m),hm⟩
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  by_cases hb : edge B x y j k * edge B x y j l ≠ 0
  · have hd' : distinct j i k l := ⟨hij.symm,hjk,hjl,hik,hil,hkl⟩
    rw [edge_comm B x y i j] at he
    obtain ⟨n,m,hm⟩ := find_rows hx hy ho hd' h₂ he hb (hg _ _ _ _ hd')
    exact .inr ⟨(⟨(j,i,k,l),hd'⟩,n,m),hm⟩
  rw [mul_assoc (4:ZMod p),not_ne_iff.mp ha] at hG
  simp only [mul_zero,zero_mul] at hG
  have hz := sq_eq_zero_iff.mp hG.symm
  rw [sub_eq_zero] at hz
  rcases mul_eq_zero.mp (not_ne_iff.mp ha) with hu | hu
  · rw [hu,zero_mul,sub_zero] at hz
    have hv := (mul_ne_zero_iff.mp (hz ▸ he : edge B x y i l * edge B x y j k ≠ 0)).2
    have hw := (mul_eq_zero.mp (not_ne_iff.mp hb)).resolve_left hv
    refine .inl ⟨i,k,j,l,⟨hik,hij,hil,hjk.symm,hkl,hjl⟩,hu,hw,?_⟩
    rw [edge_comm B x y k j,hz]
  rw [hu,zero_mul,sub_eq_zero] at hz
  have hv := (mul_ne_zero_iff.mp (hz ▸ he : edge B x y i k * edge B x y j l ≠ 0)).2
  have hw := (mul_eq_zero.mp (not_ne_iff.mp hb)).resolve_right hv
  refine .inl ⟨i,l,j,k,⟨hil,hij,hik,hjl.symm,hkl.symm,hjk⟩,hu,hw,?_⟩
  rw [edge_comm B x y l k,edge_comm B x y l j,hz]

end Shift
end
end TwoMarked.Incidence.Chart
