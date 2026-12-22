import Mathlib

/-!
# A decomposable kernel vector

The flattening columns are in lexicographic order 00, 01, 10, 11.
The equation on v says that this two-by-two tensor has rank one.
-/

namespace TwoMarked.Incidence

def Decomposable (K : Type) [Field K] (A : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∃ v : Fin 4 → K, v ≠ 0 ∧ v 0 * v 3 = v 1 * v 2 ∧
    ∀ i, ∑ j, (A i j : K) * v j = 0

end TwoMarked.Incidence
