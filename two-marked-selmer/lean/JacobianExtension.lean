import JacobianInvariant

/-! # Descent of the transverse Jacobian

A conjugator over the base field need not exist. Instead differentiate the
invariant on lines, commute those derivatives with a normed field extension,
and descend an equality of determinants. The section to be integrated
remains defined over the local field.
-/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

section Scalar
variable {K L : Type} [Field K] [Field L] (f : K →+* L)

theorem pair_map (A B : Orbit.Small K) :
    (pair A B).map f = pair (A.map f) (B.map f) := by
  ext i j
  exact map_mul f _ _

theorem slot_map (B : Mat K) (i : Fin 4) (X : Orbit.Small K) :
    (slot B i X).map f = slot (B.map f) i (X.map f) := by
  fin_cases i <;> simp [slot,Matrix.map_mul,pair_map,Matrix.transpose_map,
    Matrix.map_one f (map_zero f) (map_one f)]

theorem gen_map (i : Fin 3) : (gen i).map f = gen i := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [gen]

theorem jac_map (B : Mat K) (W : Fin 4 → Mat K) :
    (jac B W).map f = jac (B.map f) (fun i => (W i).map f) := by
  have aux (j : Col) : (direction B W j).map f =
      direction (B.map f) (fun i => (W i).map f) j := by
    cases j <;> simp [direction,slot_map,gen_map]
  ext i j
  exact congrArg (fun M : Mat L => M (row i).1 (row i).2) (aux (col j))

theorem gram_map (B : Mat K) : (gram B).map f = gram (B.map f) := by
  have h : (J : Mat K).map f = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  simp only [Orbit.gram,Matrix.map_mul,Matrix.transpose_map,h]

theorem labels_map (B : Mat K) (i : Fin 4) :
    f (labels (label B) i) = labels (label (B.map f)) i := by
  simp only [label,recover,← gram_map f B,charpoly_map,Polynomial.coeff_map]
  fin_cases i <;> simp [labels,map_ofNat,RingHom.map_det,RingHom.mapMatrix_apply]

theorem map_path (B W : Mat K) (t : K) : (B + t • W).map f = B.map f + f t • W.map f := by
  ext i j
  simp

end Scalar

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L] [CompleteSpace K]

theorem proj_map (B : Mat K) (W : Fin 4 → Mat K) :
    (projection B * rows W).map (algebraMap K L) =
      projection (B.map (algebraMap K L)) * rows (fun j => (W j).map (algebraMap K L)) := by
  let f := algebraMap K L
  let g : K →L[K] L := (Algebra.linearMap K L).toContinuousLinearMap
  have hg (x : K) : HasDerivAt f 1 x := by
    have q : g 1 = 1 := map_one f
    rw [← q]
    exact g.hasDerivAt
  ext i j
  change f _ = _
  have h := hasDerivAt_pi.mp (deriv_invariant B (W j)) i
  have h' := hasDerivAt_pi.mp (deriv_invariant (B.map f) ((W j).map f)) i
  have c := g.hasFDerivAt.comp_hasDerivAt 0 h
  have d := h'.comp_of_eq 0 (hg 0) (map_zero f).symm
  have e : (g ∘ fun t : K => labels (label (B + t • W j)) i) =
      (fun t : L => labels (label (B.map f + t • (W j).map f)) i) ∘ f := by
    ext t
    exact (labels_map f (B + t • W j) i).trans (by simp only [map_path,Function.comp_apply])
  rw [e] at c
  rw [mul_one] at d
  have h₁ := proj_eval B W i j
  have h₂ := proj_eval (B.map f) (fun j => (W j).map f) i j
  exact (congrArg f h₁).trans ((c.unique d).trans h₂.symm)

theorem det_descent [CharZero L] (B : Mat K) (W : Fin 4 → Mat K)
    {g : Fin 4 → Orbit.Small L} (h : factor g = 1)
    {a b r s : L} (e : B.map (algebraMap K L) = transform g (B0 a b r s)) :
    (jac B W).det = 48 * (projection B * rows W).det := by
  apply (algebraMap K L).injective
  rw [map_mul,map_ofNat,RingHom.map_det,RingHom.map_det,
    RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,jac_map,proj_map,e]
  exact det_transverse h _ _ _ _ _

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.det_descent
