import Mathlib

/-!
# Integral mixing at an arbitrary prime

The two-dimensional argument from Kummer and ScalarMixing applies over
each ring of ℓ-adic integers. Factoring out a single coordinate gives
a primitive vector without assuming that the two integral eigenlines
of an involution form a basis.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Matrix

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]

local notation "Plane" => Fin 2 → ℤ_[ℓ]
local notation "EndPlane" => Matrix (Fin 2) (Fin 2) ℤ_[ℓ]

/-- For every nonzero integral vector some translate leaves its line. -/
def Mixing (ρ : G →* EndPlane) : Prop :=
  ∀ v : Plane, v ≠ 0 → ∃ h : G, v 0 * (ρ h *ᵥ v) 1 - v 1 * (ρ h *ᵥ v) 0 ≠ 0

namespace Mixing

variable {ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

/-- Any nonzero row over the ℓ-adic integers is a nonzero multiple
of a row with an entry equal to one. -/
theorem primitiveFactor {r : Plane} (hr : r ≠ 0) :
    ∃ (a : ℤ_[ℓ]) (l : Plane) (i : Fin 2), a ≠ 0 ∧ l i = 1 ∧ r = a • l := by
  have aux (i : Fin 2) (hi : ∀ k, r i ∣ r k) :
      ∃ (a : ℤ_[ℓ]) (l : Plane) (i : Fin 2), a ≠ 0 ∧ l i = 1 ∧ r = a • l := by
    choose l hl using hi
    have hn : r i ≠ 0 := by
      intro he
      apply hr
      funext k
      simpa only [he, zero_mul, Pi.zero_apply] using hl k
    refine ⟨r i, l, i, hn, mul_left_cancel₀ hn ?_, funext hl⟩
    rw [mul_one, ← hl i]
  rcases ValuationRing.dvd_total (r 0) (r 1) with h | h
  · apply aux 0
    intro k
    fin_cases k
    · exact dvd_refl _
    · exact h
  · apply aux 1
    intro k
    fin_cases k
    · exact h
    · exact dvd_refl _

/-- A nonzero row of 1 + C is invariant. Removing its common factor
gives a primitive invariant row, including for involutions that do not
split integrally into their eigenspaces. -/
private theorem primitiveRow (C : EndPlane) (hsq : C * C = 1) (hd : C.det = -1) :
    ∃ (l : Plane) (i : Fin 2), l i = 1 ∧ l ᵥ* C = l := by
  have hn : C + 1 ≠ 0 := by
    intro h
    have he : C = -1 := eq_neg_of_add_eq_zero_left h
    rw [he, det_neg, det_one, Fintype.card_fin] at hd
    norm_num at hd
  have he : ∃ i, (C + 1).row i ≠ 0 := by
    by_contra! h
    apply hn
    apply Matrix.ext
    intro i j
    exact congrFun (h i) j
  obtain ⟨i, hi⟩ := he
  obtain ⟨a, l, k, ha, hk, hl⟩ := primitiveFactor hi
  refine ⟨l, k, hk, ?_⟩
  have hw : (C + 1) * C = C + 1 := by rw [add_mul, hsq, one_mul, add_comm]
  have hm := congrArg (fun M : EndPlane => M.row i) hw
  change ((C + 1) * C).row i = (C + 1).row i at hm
  rw [row_mul_eq_vecMul_row, hl, smul_vecMul] at hm
  funext k
  exact mul_left_cancel₀ ha (congrFun hm k)

/-- A primitive coordinate equal to one reads off the scalar directly. -/
theorem primitive_collinear {v w : Plane} {i : Fin 2} (hi : v i = 1)
    (h : v 0 * w 1 - v 1 * w 0 = 0) : w = w i • v := by
  have hm := sub_eq_zero.mp h
  funext j
  fin_cases i <;> fin_cases j <;> simp_all [mul_comm]

private def wedge (v w : Plane) : ℤ_[ℓ] := v 0 * w 1 - v 1 * w 0

private theorem wedge_mulVec (M : EndPlane) (v w : Plane) :
    wedge (M *ᵥ v) (M *ᵥ w) = M.det * wedge v w := by
  simp only [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

private theorem wedge_ne_of_opposite {C : EndPlane} {v w : Plane}
    (hv : v ≠ 0) (hw : w ≠ 0) (hp : C *ᵥ v = v) (hm : C *ᵥ w = -w) : wedge v w ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have he : v i • w = w i • v := by
    have hmul := sub_eq_zero.mp h
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
  have hh := congrArg (fun x => C *ᵥ x) he
  simp only [mulVec_smul, hp, hm, smul_neg] at hh
  rw [← he] at hh
  apply smul_ne_zero (two_ne_zero : (2 : ℤ_[ℓ]) ≠ 0) (smul_ne_zero hi hw)
  rw [two_smul, ← neg_eq_iff_add_eq_zero]
  exact hh

private theorem nonzero_det (ρ : G →* EndPlane) (g : G) : (ρ g).det ≠ 0 :=
  left_ne_zero_of_mul (show (ρ g).det * (ρ g⁻¹).det ≠ 0 by
    rw [← det_mul, ← map_mul, mul_inv_cancel, map_one, det_one]
    exact one_ne_zero)

/-- If the two witnesses each preserve the other line, their product
moves both lines. No choice of a simultaneous integral basis is needed. -/
private theorem moves_both (hρ : Mixing ρ) {x y : Plane} {i j : Fin 2}
    (hx : x i = 1) (hy : y j = 1) :
    ∃ g : G, wedge x (ρ g *ᵥ x) ≠ 0 ∧ wedge y (ρ g *ᵥ y) ≠ 0 := by
  have hx0 : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h i))
  have hy0 : y ≠ 0 := fun h => one_ne_zero (hy.symm.trans (congrFun h j))
  obtain ⟨g, hg⟩ := hρ x hx0
  obtain ⟨h, hh⟩ := hρ y hy0
  by_cases hgy : wedge y (ρ g *ᵥ y) = 0
  · by_cases hhx : wedge x (ρ h *ᵥ x) = 0
    · refine ⟨g * h, ?_, ?_⟩
      · have he := primitive_collinear hx hhx
        have hn : (ρ h *ᵥ x) i ≠ 0 := by
          intro hz
          rw [hz, zero_smul] at he
          apply hx0
          have hhx' := congrArg (fun v => ρ h⁻¹ *ᵥ v) he
          simpa only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec,
            mulVec_zero] using hhx'
        rw [map_mul, ← mulVec_mulVec, he, mulVec_smul]
        rw [show ∀ (a : ℤ_[ℓ]) (v : Plane), wedge x (a • v) = a * wedge x v by
          intro a v
          simp only [wedge, Pi.smul_apply, smul_eq_mul]
          ring]
        exact mul_ne_zero hn hg
      · intro hz
        rw [map_mul, ← mulVec_mulVec] at hz
        have he := wedge_mulVec (ρ g) y (ρ h *ᵥ y)
        rw [primitive_collinear hy hgy,
          show ∀ (a : ℤ_[ℓ]) (v : Plane), wedge (a • y) v = a * wedge y v by
            intro a v
            simp only [wedge, Pi.smul_apply, smul_eq_mul]
            ring, hz, mul_zero] at he
        exact mul_ne_zero (nonzero_det ρ g) hh he.symm
    · exact ⟨h, hhx, hh⟩
  · exact ⟨g, hg, hgy⟩

private theorem moved_eigenvector {C H : EndPlane} {v : Plane} (hd : C.det = -1)
    (he : C *ᵥ v = v ∨ C *ᵥ v = -v) (hm : wedge v (H *ᵥ v) ≠ 0) :
    (C * H - H * C) *ᵥ v ≠ 0 := by
  intro hz
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero] at hz
  have hw := wedge_mulVec C v (H *ᵥ v)
  rw [hz, hd, neg_one_mul] at hw
  have hw' : wedge v (H *ᵥ v) = -wedge v (H *ᵥ v) := by
    rcases he with h | h
    · rwa [h] at hw
    · simpa only [h, mulVec_neg, wedge, Pi.neg_apply, neg_mul_neg] using hw
  apply mul_ne_zero (two_ne_zero : (2 : ℤ_[ℓ]) ≠ 0) hm
  rw [two_mul, ← eq_neg_iff_add_eq_zero]
  exact hw'

/-- The commutator sends each moved eigenvector to a nonzero vector
in the opposite eigenline. Consequently it has nonzero determinant. -/
private theorem commutator_det {C H : EndPlane} {x y : Plane} (hs : C * C = 1) (hd : C.det = -1)
    (hx : C *ᵥ x = x) (hy : C *ᵥ y = -y)
    (hmx : wedge x (H *ᵥ x) ≠ 0) (hmy : wedge y (H *ᵥ y) ≠ 0) :
    (C * H - H * C).det ≠ 0 := by
  let A := C * H - H * C
  have hA : C * A = -(A * C) := by
    dsimp [A]
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc C H, mul_assoc H C, hs,
      one_mul, mul_one, neg_sub]
  have hanti (v : Plane) : C *ᵥ (A *ᵥ v) = -(A *ᵥ (C *ᵥ v)) := by
    rw [mulVec_mulVec, hA, neg_mulVec, mulVec_mulVec]
  have hne : wedge (A *ᵥ y) (A *ᵥ x) ≠ 0 := wedge_ne_of_opposite
    (moved_eigenvector hd (.inr hy) hmy) (moved_eigenvector hd (.inl hx) hmx)
    (by rw [hanti, hy, mulVec_neg, neg_neg]) (by rw [hanti, hx])
  rw [wedge_mulVec] at hne
  exact left_ne_zero_of_mul hne

private theorem trace_from_commutator {C H I : EndPlane} (hs : C * C = 1)
    (hd : C.det = -1) (hi : I * H = 1) (hn : (C * H - H * C).det ≠ 0) :
    (C * H * C * I).trace ≠ 2 := by
  let M := C * H * C * I
  have hdet : M.det = 1 := by
    dsimp [M]
    rw [det_mul, det_mul, det_mul, hd]
    calc
      _ = I.det * H.det := by ring
      _ = 1 := by rw [← det_mul, hi, det_one]
  have he : (M - 1).det = M.det + 1 - M.trace := by
    simp only [det_fin_two, trace_fin_two]
    norm_num
    ring
  have hw : (M - 1) * H * C = C * H - H * C := by
    dsimp [M]
    rw [sub_mul, one_mul, mul_assoc _ I H, hi, mul_one, sub_mul, mul_assoc, hs, mul_one]
  intro ht
  change M.trace = 2 at ht
  apply hn
  rw [← hw, det_mul, det_mul, he, hdet, ht]
  ring

/-- Mixing supplies a conjugate of C whose product with C has trace
different from two. The eigenspaces need only split over the fraction field. -/
theorem trace_ne_two (hρ : Mixing ρ) (c : G) (hc : c * c = 1)
    (hd : (ρ c).det = -1) :
    ∃ h : G, (ρ c * ρ h * ρ c * ρ h⁻¹).trace ≠ 2 := by
  have hs : ρ c * ρ c = 1 := by rw [← map_mul, hc, map_one]
  obtain ⟨x, i, hi, hx⟩ := primitiveRow (ρ c)ᵀ
    (by rw [← transpose_mul, hs, transpose_one]) (by rw [det_transpose, hd])
  obtain ⟨y, j, hj, hy⟩ := primitiveRow (-ρ c)ᵀ
    (by rw [← transpose_mul, neg_mul_neg, hs, transpose_one])
    (by rw [det_transpose, det_neg, Fintype.card_fin, hd]; norm_num)
  rw [vecMul_transpose] at hx
  rw [vecMul_transpose, neg_mulVec, neg_eq_iff_eq_neg] at hy
  obtain ⟨h, hm, hn⟩ := moves_both hρ hi hj
  exact ⟨h, trace_from_commutator hs hd (by rw [← map_mul, inv_mul_cancel, map_one])
    (commutator_det hs hd hx hy hm hn)⟩

end Mixing

#print axioms Mixing.trace_ne_two
#print axioms Mixing.primitiveFactor
#print axioms Mixing.primitive_collinear

end PrimeTwists.ShaProof
