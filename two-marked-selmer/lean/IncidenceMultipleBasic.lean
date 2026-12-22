import IncidenceGeometric
import IncidenceGram

/-! # Flattening an integer four-tensor in any slot order

The integral coordinates are numbered by Flags.index. The row and
column indices use the lexicographic convention of the determinant form.
-/

noncomputable section
namespace TwoMarked.Incidence.Geometric
open Matrix
open TwoMarked.Orbit (coord hi lo)

def slots (π : Equiv.Perm (Fin 4)) :
    Fin 4 × Fin 4 ≃ (Fin 4 → Fin 2) where
  toFun ij k := ![hi ij.1,lo ij.1,hi ij.2,lo ij.2] (π.symm k)
  invFun a := (coord (a (π 0), a (π 1)), coord (a (π 2), a (π 3)))
  left_inv := by
    rintro ⟨i,j⟩
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext (coord.apply_symm_apply i) (coord.apply_symm_apply j)
  right_inv := by
    intro a
    funext k
    obtain ⟨i,rfl⟩ := π.surjective k
    have hh (x y : Fin 2) : hi (coord (x,y)) = x := congrArg Prod.fst
      (coord.symm_apply_apply (x,y))
    have hl (x y : Fin 2) : lo (coord (x,y)) = y := congrArg Prod.snd
      (coord.symm_apply_apply (x,y))
    simp only [Equiv.symm_apply_apply,hh,hl]
    fin_cases i <;> rfl

def flat (π : Equiv.Perm (Fin 4)) (B : Tensor) : Gram.IMat :=
  Matrix.of fun i j => B (Flags.index (slots π (i,j)))

theorem flat_injective (π : Equiv.Perm (Fin 4)) : Function.Injective (flat π) := by
  intro B C h
  funext k
  obtain ⟨a,rfl⟩ := Flags.index.surjective k
  obtain ⟨⟨i,j⟩,rfl⟩ := (slots π).surjective a
  exact congrArg (fun X : Gram.IMat => X i j) h

theorem flat_bound (π : Equiv.Perm (Fin 4)) {r : ℕ} {B : Tensor}
    (h : B ∈ Transference.cube 16 r) (i j : Fin 4) : |flat π B i j| ≤ (r : ℤ) :=
  abs_le.mpr (Transference.mem_cube.mp h _)

private def turn : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

def flipSlots (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) := turn.trans π

theorem flipSlots_apply (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    flipSlots π i = π (![2,3,0,1] i) := by fin_cases i <;> rfl

theorem flat_flip (π : Equiv.Perm (Fin 4)) (B : Tensor) :
    flat (flipSlots π) B = (flat π B)ᵀ := by
  ext i j
  change B (Flags.index (slots (flipSlots π) (i,j))) = B (Flags.index (slots π (j,i)))
  congr 2
  funext k
  obtain ⟨k,rfl⟩ := π.surjective k
  change ![hi i,lo i,hi j,lo j] (turn.symm (π.symm (π k))) =
    ![hi j,lo j,hi i,lo i] (π.symm (π k))
  rw [π.symm_apply_apply]
  fin_cases k <;> rfl

variable {K : Type} [Field K]

def pureVec (x y : Row K) : Fin 4 → K := fun i => x (hi i) * y (lo i)

theorem pureVec_ne {x y : Row K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pureVec x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  intro h
  have e : pureVec x y (coord (i,j)) = 0 := congrFun h _
  change x (coord.symm (coord (i,j))).1 * y (coord.symm (coord (i,j))).2 = 0 at e
  rw [Equiv.symm_apply_apply] at e
  exact mul_ne_zero hi hj e

theorem value_flat (B : Tensor) (π : Equiv.Perm (Fin 4)) (v : Frame K) :
    value B v = pureVec (v (π 0)) (v (π 1)) ⬝ᵥ
      ((Gram.«over» K (flat π B)) *ᵥ pureVec (v (π 2)) (v (π 3))) := by
  unfold value
  rw [← (slots π).sum_comp, Fintype.sum_prod_type]
  simp only [dotProduct,mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.prod_comp π, Fin.prod_univ_four]
  simp only [slots, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Gram.«over»,flat,
    Matrix.of_apply,Matrix.map_apply,pureVec]
  simp
  ring

theorem Singular.flat_rows {B : Tensor} {v : Frame K}
    (hv : Singular B v) (π : Equiv.Perm (Fin 4)) :
    let x := v (π 0)
    let y := v (π 1)
    let z := Gram.«over» K (flat π B) *ᵥ pureVec (v (π 2)) (v (π 3))
    y 0 * z 0 + y 1 * z 1 = 0 ∧ y 0 * z 2 + y 1 * z 3 = 0 ∧
    x 0 * z 0 + x 1 * z 2 = 0 ∧ x 0 * z 1 + x 1 * z 3 = 0 := by
  have h₀ (j : Fin 2) := hv.2 (π 0) j
  have h₁ (j : Fin 2) := hv.2 (π 1) j
  simp [value_flat B π,π.injective.eq_iff] at h₀ h₁
  refine ⟨?_,?_,?_,?_⟩
  · simpa [dotProduct, Fin.sum_univ_four, pureVec, hi, lo, unit] using h₀.1
  · simpa [dotProduct, Fin.sum_univ_four, pureVec, hi, lo, unit] using h₀.2
  · simpa [dotProduct, Fin.sum_univ_four, pureVec, hi, lo, unit] using h₁.1
  · simpa [dotProduct, Fin.sum_univ_four, pureVec, hi, lo, unit] using h₁.2

end TwoMarked.Incidence.Geometric
