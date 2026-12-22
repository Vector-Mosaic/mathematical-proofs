import OrbitBasic

/-!
# Coordinates for the local orbit map

Use the flattening 12 | 34. The tangent columns consist of four copies
of the basis (H,E,F) of sl₂, followed by derivatives in (a,b,r,s).
The permutations row and col group the entries by weight. They are used
only to fix the sign of a determinant, and do not rescale the measures.
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

abbrev Idx := Fin 4 × Fin 4
abbrev Lie := Fin 3 × Fin 4
abbrev Col := Lie ⊕ Fin 4

def row : Idx ≃ Idx where
  toFun p := ![![(1,3),(0,3),(1,1),(1,2)],
               ![(3,3),(1,0),(0,2),(0,1)],
               ![(0,0),(2,3),(3,1),(3,2)],
               ![(3,0),(2,2),(2,1),(2,0)]] p.1 p.2
  invFun p := ![![(2,0),(1,3),(1,2),(0,1)],
                ![(1,1),(0,2),(0,3),(0,0)],
                ![(3,3),(3,2),(3,1),(2,1)],
                ![(3,0),(2,2),(2,3),(1,0)]] p.1 p.2
  left_inv := by decide
  right_inv := by decide

open Sum in
def col : Idx ≃ Col where
  toFun p := ![![inr 1,inl (1,0),inr 2,inr 3],
               ![inr 0,inl (2,1),inl (2,2),inl (2,3)],
               ![inl (0,0),inl (0,1),inl (0,2),inl (0,3)],
               ![inl (1,1),inl (1,2),inl (1,3),inl (2,0)]] p.1 p.2
  invFun := Sum.elim (fun p => ![![(2,0),(2,1),(2,2),(2,3)],
                                 ![(0,1),(3,0),(3,1),(3,2)],
                                 ![(3,3),(1,1),(1,2),(1,3)]] p.1 p.2)
                      ![(1,0),(0,0),(0,2),(0,3)]
  left_inv := by decide
  right_inv := by decide

variable {K : Type} [CommRing K]

def gen : Fin 3 → Orbit.Small K :=
  ![!![1,0;0,-1], !![0,1;0,0], !![0,0;1,0]]

/-- Infinitesimal action in a single slot. -/
def slot (B : Mat K) (i : Fin 4) (X : Orbit.Small K) : Mat K :=
  ![pair X 1 * B, pair 1 X * B, B * (pair X 1)ᵀ, B * (pair 1 X)ᵀ] i

def direction (B : Mat K) (W : Fin 4 → Mat K) : Col → Mat K :=
  Sum.elim (fun t => slot B t.2 (gen t.1)) W

def raw (B : Mat K) (W : Fin 4 → Mat K) : Matrix Idx Col K :=
  Matrix.of fun i j => direction B W j i.1 i.2

/-- The orbit and label tangent columns in weight order. -/
def jac (B : Mat K) (W : Fin 4 → Mat K) : Matrix Idx Idx K :=
  (raw B W).submatrix row col

/-- The constant derivative columns of the section B₀. -/
def base : Fin 4 → Mat K :=
  ![!![0,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,1],
    !![0,0,0,0; 0,0,0,1; 0,0,0,0; 0,0,0,0],
    !![0,0,0,-1; 0,0,1,0; 0,0,0,0; 0,0,0,0],
    !![0,0,0,0; 0,-1,1,0; 0,0,0,0; 0,0,0,0]]

theorem B0_diff (a b r s a' b' r' s' : K) :
    B0 (a+a') (b+b') (r+r') (s+s') - B0 a b r s =
    ∑ i : Fin 4, ![a',b',r',s'] i • base i := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B0, base, Fin.sum_univ_four]
  ring

/-- The determinant of an upper block-triangular matrix with these indices. -/
theorem det_blocks (M : Matrix Idx Idx K) (h : M.BlockTriangular Prod.fst) :
    M.det = ∏ i : Fin 4, (M.submatrix (Prod.mk i) (Prod.mk i)).det := by
  rw [h.det, Finset.image_univ_of_surjective
    (show Function.Surjective (Prod.fst : Idx → Fin 4) from fun a => ⟨(a,0),rfl⟩)]
  refine Finset.prod_congr rfl ?_
  intro i _
  let e : Fin 4 ≃ {a : Idx // a.1 = i} := {
    toFun := fun j => ⟨(i,j),rfl⟩
    invFun := fun a => a.1.2
    left_inv := fun j => rfl
    right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl) }
  exact (Matrix.det_submatrix_equiv_self e (M.toSquareBlock Prod.fst i)).symm

end TwoMarked.Jacobian
