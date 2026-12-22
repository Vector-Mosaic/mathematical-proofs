import JacobianDerivative

/-!
# Differentiating the two identities for the invariant map

Along one infinitesimal group direction the determinant factor changes by
a term of order two at worst. Along an invariant coordinate on the zero
section the label changes by exactly the corresponding coordinate vector.
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

section Ring
variable {K : Type} [Field K]

def action (g : Fin 4 → Orbit.Small K) : Mat K →ₗ[K] Mat K where
  toFun := transform g
  map_add' U V := by simp only [transform,Matrix.add_mul,Matrix.mul_add]
  map_smul' c U := by simp [transform]

theorem slot_one (B : Mat K) (i : Fin 4) : slot B i 1 = B := by
  fin_cases i <;> simp [slot]

theorem slot_line (B : Mat K) (i : Fin 4) (X : Orbit.Small K) (t : K) :
    B + t • slot B i X = transform (active i (1 + t • X)) B := by
  rw [← slot_action]
  change B + t • slotMap B i X = slotMap B i (1+t • X)
  rw [map_add,map_smul]
  exact congrArg (· + _) (slot_one B i).symm

theorem active_factor (i : Fin 4) (g : Orbit.Small K) : factor (active i g) = g.det := by
  fin_cases i <;> simp [active,factor]

theorem gen_factor (i : Fin 4) (j : Fin 3) (t : K) :
    factor (active i (1 + t • gen j)) = 1 - (if j = 0 then t^2 else 0) := by
  rw [active_factor]
  fin_cases j <;> simp [det_fin_two,gen]
  ring

end Ring

variable {K : Type} [NontriviallyNormedField K]

theorem deriv_factor (i : Fin 4) (j : Fin 3) :
    HasDerivAt (fun t : K => factor (active i (1 + t • gen (K := K) j))) 0 0 := by
  simp_rw [gen_factor]
  by_cases h : j = 0
  · simp only [h,ite_true]
    simpa using (((hasDerivAt_id' (0 : K)).pow 2).const_sub 1)
  · simp only [h,ite_false,sub_zero]
    exact hasDerivAt_const _ _

theorem deriv_dilate {f : K → K} (h : HasDerivAt f 0 0) (A : Data K) :
    HasDerivAt (fun t => labels (dilate (f t) A)) 0 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [dilate,labels] using (h.mul_const A.1)
  · simpa [dilate,labels] using ((h.pow 3).mul_const A.2.1)
  · simpa [dilate,labels] using ((h.pow 2).mul_const A.2.2.1)
  · simpa [dilate,labels] using ((h.pow 2).mul_const A.2.2.2)

theorem dp_slot (B : Mat K) (i : Fin 4) (j : Fin 3) :
    dp (pack B) (pack (slot B i (gen j))) = 0 := by
  have hv := deriv_invariant B (slot B i (gen j))
  simp_rw [slot_line,label_transform] at hv
  exact hv.unique (deriv_dilate (deriv_factor i j) (label B))

theorem proj_vertical (B : Mat K) : projection B * vertical B = 0 := by
  ext i j
  exact (proj_eval B (fun k : Lie => slot B k.2 (gen k.1)) i j).trans (congrFun (dp_slot B _ _) i)

variable [CharZero K]

theorem label_line (a b r s : K) (j : Fin 4) (t : K) :
    labels (label (B0 a b r s + t • base j)) =
      labels (a,b,r,s) + t • (Pi.single j 1 : Y K) := by
  let v : Y K := t • Pi.single j 1
  have q := B0_diff a b r s (v 0) (v 1) (v 2) (v 3)
  have w : ![v 0,v 1,v 2,v 3] = v := by ext k; fin_cases k <;> rfl
  rw [w] at q
  have e : (∑ i : Fin 4, v i • base (K := K) i) = t • base (K := K) j := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro i _ h
      simp [v,Pi.single_eq_of_ne h]
    · simp
  rw [e] at q
  rw [add_comm,← sub_eq_iff_eq_add.mp q,label_B0]
  change _ = _ + v
  ext i
  fin_cases i <;> rfl

theorem dp_section {g : Fin 4 → Orbit.Small K} (h : factor g = 1) (a b r s : K) (j : Fin 4) :
    dp (pack (transform g (B0 a b r s))) (pack (transform g (base j))) = Pi.single j 1 := by
  have hv := deriv_invariant (transform g (B0 a b r s)) (transform g (base j))
  have e (t : K) : transform g (B0 a b r s) + t • transform g (base j) =
      transform g (B0 a b r s + t • base j) := by
    change action g _ + t • action g _ = action g _
    rw [map_add,map_smul]
  simp_rw [e,label_invariant h,label_line] at hv
  exact hv.unique (deriv_line _ _)

theorem proj_section {g : Fin 4 → Orbit.Small K} (h : factor g = 1) (a b r s : K) :
    projection (transform g (B0 a b r s)) * rows (transform g ∘ base) = 1 := by
  ext i j
  apply (proj_eval (transform g (B0 a b r s)) (transform g ∘ base) i j).trans
  simp [dp_section h,Matrix.one_apply, Pi.single_apply]

theorem det_transverse {g : Fin 4 → Orbit.Small K} (h : factor g = 1)
    (a b r s : K) (W : Fin 4 → Mat K) :
    (jac (transform g (B0 a b r s)) W).det =
      48 * (projection (transform g (B0 a b r s)) * rows W).det :=
  det_arbitrary h a b r s _ (proj_vertical _) (proj_section h a b r s) W

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.det_transverse
