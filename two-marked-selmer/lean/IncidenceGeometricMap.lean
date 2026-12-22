import IncidenceGeometric

/-! The same integer tensor and the same flags across coefficient rings. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset
open scoped Classical

variable {K D : Type} [CommRing K] [CommRing D] (f : K →+* D)

def map (v : Frame K) : Frame D := fun i j => f (v i j)

theorem map_value (B : Tensor) (v : Frame K) : f (value B v) = value B (map f v) := by
  simp [value,map,map_sum,map_prod]

theorem map_coeff (B : Tensor) (v w : Frame K) (I : Finset (Fin 4)) :
    f (coeff B v w I) = coeff B (map f v) (map f w) I := by
  rw [coeff,coeff,map_value]
  congr 1
  funext i j
  by_cases h : i ∈ I <;> simp [map,select,h]

theorem map_M (B : Tensor) (v w : Frame K) :
    f.mapMatrix (M B v w) = M B (map f v) (map f w) := by
  ext i j
  by_cases h : i = j <;> simp [M,h,map_coeff]

theorem map_n (B : Tensor) (v w : Frame K) (i : Fin 4) :
    f (n B v w i) = n B (map f v) (map f w) i := map_coeff f B v w _

theorem map_t (B : Tensor) (v w : Frame K) :
    f (t B v w) = t B (map f v) (map f w) := map_value f B w

theorem map_border (B : Tensor) (v w : Frame K) :
    f.mapMatrix (border B v w) = border B (map f v) (map f w) := by
  ext i j
  change f (border B v w i j) = _
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [border_last_last,border_last_last,map_mul,map_ofNat,map_t]
  · rw [border_last_cast,border_last_cast,map_n]
  · rw [border_cast_last,border_cast_last,map_n]
  · rw [border_cast_cast,border_cast_cast,← map_M]; rfl

theorem map_L (B : Tensor) (v w : Frame K) : f (L B v w) = L B (map f v) (map f w) := by
  rw [L,L,RingHom.map_det,map_border]

theorem map_update (v : Frame K) (i : Fin 4) (j : Fin 2) :
    map f (Function.update v i (unit j)) = Function.update (map f v) i (unit j) := by
  funext a b
  by_cases h : a = i <;> simp [h,unit,map]

theorem singular_map_iff (hf : Function.Injective f) (B : Tensor) (v : Frame K) :
    Singular B (map f v) ↔ Singular B v := by
  have h (i : Fin 4) : map f v i = 0 ↔ v i = 0 := by
    simp [funext_iff,map,map_eq_zero_iff f hf]
  simp only [Singular,ne_eq,h,← map_update,← map_value,map_eq_zero_iff f hf]

end TwoMarked.Incidence.Geometric
