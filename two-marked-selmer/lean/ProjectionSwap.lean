import ProjectionShift
import QuarticTensorMap

/-! Retaining slots 1,3 amounts to interchanging r and s. -/

noncomputable section
namespace TwoMarked.Projection
open Orbit
open Matrix hiding J gram

/-- Interchange bits two and three on the tensor coordinates. -/
def cross : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4) where
  toFun ij := (coord (hi ij.1,hi ij.2),coord (lo ij.1,lo ij.2))
  invFun ij := (coord (hi ij.1,hi ij.2),coord (lo ij.1,lo ij.2))
  left_inv := by decide
  right_inv := by decide

def switches {K : Type} (g : Fin 4 → Orbit.Small K) : Fin 4 → Orbit.Small K :=
  ![g 0,g 2,g 1,g 3]

section
variable {K : Type} [CommRing K]

theorem transform_sum (g : Fin 4 → Orbit.Small K) (B : Mat K) (i j : Fin 4) :
    transform g B i j = ∑ uv : Fin 4 × Fin 4, pair (g 0) (g 1) i uv.1 *
      B uv.1 uv.2 * pair (g 2) (g 3) j uv.2 := by
  simp only [transform, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem middle_transform (g : Fin 4 → Orbit.Small K) (B : Mat K) :
    middle (transform g B) = transform (switches g) (middle B) := by
  have hi' (k l : Fin 2) : hi (coord (k,l)) = k :=
    congrArg Prod.fst (coord.symm_apply_apply (k,l))
  have lo' (k l : Fin 2) : lo (coord (k,l)) = l :=
    congrArg Prod.snd (coord.symm_apply_apply (k,l))
  ext i j
  rw [middle, Matrix.of_apply, transform_sum, transform_sum, ← Equiv.sum_comp cross]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ _
  simp [cross, switches, middle, pair, hi', lo']
  ring

theorem middle_B0 (a b r s : K) : middle (B0 a b r s) = B0 a b s r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B0, middle, coord, hi, lo, add_comm]

def reroute (i : Fin 2) (g : G' K) : G' K :=
  ⟨![g.val, switches g.val] i, by
    fin_cases i
    · exact g.property
    · rw [← g.property]
      simp [switches, factor]
      ring⟩

theorem flat_smul (i : Fin 2) (g : G' K) (B : Mat K) :
    flat i (g • B) = reroute i g • flat i B := by
  fin_cases i
  · rfl
  · exact middle_transform g.val B

theorem flat_orbit {B D : Mat K} {i : Fin 2} (h : ∃ g : G' K, g • flat i B = flat i D) :
    ∃ g : G K, g • B = D := by
  obtain ⟨g,hg⟩ := h
  refine ⟨project (reroute i g), ?_⟩
  simpa only [flat_smul, flat_involutive, project_smul] using congrArg (flat i) hg

end

variable {K : Type} [Field K] [CharZero K] {B D : Mat K} {a b r s : K}

theorem middle_label (hb : label B = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0) :
    label (middle B) = (a,b,s,r) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hd' : (weier (φ a) (φ b) (φ r) (φ s)).Δ ≠ 0 := by
    rw [← map_weier_delta]
    exact (map_ne_zero φ).mpr hd
  have hr' : φ r + 2*φ s ≠ 0 := by
    simpa only [map_add, map_mul, map_ofNat] using (map_ne_zero φ).mpr hr
  obtain ⟨g,hg⟩ := (smooth_fiber hd' hr').mp (map_label_of_eq φ hb)
  obtain ⟨g,rfl⟩ := project_surjective g
  have hm : label (φ.mapMatrix (middle B)) = (φ a,φ b,φ s,φ r) := by
    change label (flat 1 (φ.mapMatrix B)) = _
    rw [← hg, project_smul, flat_smul, G'.smul_def,
      label_invariant (reroute 1 g).property]
    change label (middle _) = _
    rw [middle_B0, label_B0]
  rw [map_label] at hm
  simp only [Prod.mk.injEq, φ.injective.eq_iff] at hm
  exact Prod.ext hm.1 (Prod.ext hm.2.1 (Prod.ext hm.2.2.1 hm.2.2.2))

theorem flat_label (i : Fin 2) (hb : label B = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0) :
    label (flat i B) = (a,b,![r,s] i,![s,r] i) := by
  fin_cases i
  · exact hb
  · exact middle_label hb hd hr

theorem recover_orbit (i : Fin 2)
    (hb : label B = (a,b,r,s)) (hd : label D = (a,b,r,s))
    (hΔ : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0) (hs : s+2*r ≠ 0)
    (he : form i B = form i D) : ∃ g : G K, g • B = D := by
  apply flat_orbit (i := i)
  exact recover_orbit_front (flat_label i hb hΔ hr) (flat_label i hd hΔ hr)
    (by fin_cases i; exact hr; exact hs) he

end TwoMarked.Projection

#print axioms TwoMarked.Projection.recover_orbit

