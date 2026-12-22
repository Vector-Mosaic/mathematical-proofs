import IncidenceTriplePencil

/-!
# Six surviving coordinates in an opposite basis

The multilinear inverse is the product of the four two-by-two adjugates.
The common determinant is absorbed in the parameters of the six edges.
-/

namespace TwoMarked.Incidence.Chart.Triple

open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

abbrev Corner := Fin 4 → Fin 2
def support (b : Corner) := univ.filter fun i => b i = 0
abbrev Edge := {b : Corner // (support b).card = 2}

theorem card_edge : Fintype.card Edge = 6 := by decide

def dual {K : Type} [CommRing K] (X Y : Fin 2 → K) (a b : Fin 2) : K :=
  if b = 0 then (if a = 0 then Y 1 else -(Y 0))
  else (if a = 0 then -(X 1) else X 0)

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x y : Flag p}

def vec (u : Pt p) (a : Fin 2) : ZMod p := line u a

def face (x y : Flag p) (b : Corner) : Flag p := fun i => if b i = 0 then x i else y i

def adj (x y : Flag p) (a b : Corner) : ZMod p :=
  ∏ i, dual (vec (x i)) (vec (y i)) (a i) (b i)

private theorem slot (u v : Pt p) (a c : Fin 2) :
    ∑ b : Fin 2, dual (vec u) (vec v) a b * vec (if b = 0 then u else v) c =
      if a = c then det u v else 0 := by
  rw [Fin.sum_univ_two]
  fin_cases a <;> fin_cases c <;> simp [dual, vec, det] <;> ring

private theorem contract (x y : Flag p) (a c : Corner) :
    ∑ b : Corner, adj x y a b * (∏ i, vec (face x y b i) (c i)) =
      if a = c then ∏ i, det (x i) (y i) else 0 := by
  let f (i : Fin 4) (b : Fin 2) := dual (vec (x i)) (vec (y i)) (a i) b *
    vec (if b = 0 then x i else y i) (c i)
  have he := Fintype.prod_sum (κ := fun _ : Fin 4 => Fin 2) f
  unfold f at he
  simp_rw [slot, prod_mul_distrib] at he
  unfold adj face
  rw [← he]
  split
  · subst c
    simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

private theorem adjugate (B : Tensor) (x y : Flag p) (a : Corner) :
    ∑ b : Corner, adj x y a b * value B (face x y b) =
      (B (index a) : ZMod p) * ∏ i, det (x i) (y i) := by
  have hv (w : Flag p) : value B w =
      ∑ c : Corner, (B (index c) : ZMod p) * ∏ i, vec (w i) (c i) := by
    simp only [value, eval, Int.cast_sum, Int.cast_mul, Int.cast_prod, lift_line, vec]
  simp_rw [hv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hw (c : Corner) :
      ∑ b : Corner, adj x y a b * ((B (index c) : ZMod p) * ∏ i, vec (face x y b i) (c i)) =
        (B (index c) : ZMod p) * (if a = c then ∏ i, det (x i) (y i) else 0) := by
    rw [← contract x y a c, Finset.mul_sum]
    exact sum_congr rfl fun b _ => mul_left_comm _ _ _
  simp_rw [hw]
  rw [sum_eq_single a]
  · simp
  · intro b _ h
    simp [h.symm]
  · simp

private theorem off_edges (hx : B ∈ A x) (hy : B ∈ A y) (b : Corner)
    (h : (support b).card ≠ 2) : value B (face x y b) = 0 := by
  by_cases hl : 3 ≤ (support b).card
  · apply near hx _ hl
    intro i hi
    simp [face, (mem_filter.mp hi).2]
  have hr : 3 ≤ (support b)ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  apply near hy _ hr
  intro i hi
  simp only [support, mem_compl, mem_filter, mem_univ, true_and] at hi
  simp [face, hi]

theorem expand_edges (hx : B ∈ A x) (hy : B ∈ A y) (hxy : ∀ i, x i ≠ y i)
    (a : Corner) :
    ∑ b : Edge, adj x y a b.val * (value B (face x y b.val) / ∏ i, det (x i) (y i)) =
      (B (index a) : ZMod p) := by
  have hd : (∏ i, det (x i) (y i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => mt (det_eq_zero _ _).mp (hxy i)
  have hh := adjugate B x y a
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b : Corner => (support b).card = 2)] at hh
  have hz : ∑ b : {b : Corner // ¬(support b).card = 2},
      adj x y a b.val * value B (face x y b.val) = 0 :=
    sum_eq_zero fun b _ => by rw [off_edges hx hy _ b.property, mul_zero]
  rw [hz, add_zero] at hh
  simp_rw [← mul_div_assoc, ← Finset.sum_div, hh, mul_div_cancel_right₀ _ hd]

end
end TwoMarked.Incidence.Chart.Triple
