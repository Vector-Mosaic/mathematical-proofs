import OrbitBasic
import TransferenceFlags

/-! Bridge the flattening convention to the two integral flag lattices. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

def bits : (Fin 4 × Fin 4) ≃ (Fin 4 → Fin 2) where
  toFun ij := ![hi ij.1,lo ij.1,hi ij.2,lo ij.2]
  invFun b := (coord (b 0,b 1),coord (b 2,b 3))
  left_inv := by decide
  right_inv := by decide

def pack (B : Mat ℤ) : Transference.Vec 16 :=
  fun i => let v := bits.symm (Flags.index.symm i); B v.1 v.2

def unpack (v : Transference.Vec 16) : Mat ℤ :=
  Matrix.of fun i j => v (Flags.index (bits (i,j)))

@[simp] theorem unpack_pack (B : Mat ℤ) : unpack (pack B) = B := by
  ext i j
  simp [pack,unpack]

@[simp] theorem pack_unpack (v : Transference.Vec 16) : pack (unpack v) = v := by
  funext i
  simp [pack,unpack]

def coordinates : Mat ℤ ≃+ Transference.Vec 16 where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack
  map_add' _ _ := rfl

theorem eval_pack (B : Mat ℤ) (x : Flags.Inputs) :
    Flags.eval (pack B) x = ∑ i, ∑ j, B i j *
      (x 0 (hi i) * x 1 (lo i) * x 2 (hi j) * x 3 (lo j)) := by
  unfold Flags.eval
  rw [← Equiv.sum_comp bits, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pack, Equiv.symm_apply_apply, Fin.prod_univ_four]
  rfl

end TwoMarked.Orbit
