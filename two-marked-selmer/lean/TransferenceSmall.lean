import TransferenceRoots

/-! # Counting the tensors with small discriminant -/

namespace TwoMarked.Pencil

open TwoMarked.Orbit Finset
open scoped Classical

abbrev Coeff := Fin 4 × Fin 4

def corners (n : ℕ) : Finset (Coeff → ℤ) :=
  Fintype.piFinset (fun j => if j = (0,0) then {0} else Icc (-(n:ℤ)) n)

theorem card_corners (n : ℕ) : (corners n).card = (2*n+1)^15 := by
  rw [corners, Fintype.card_piFinset,
    ← mul_prod_erase _ _ (mem_univ ((0,0) : Coeff))]
  simp only [ite_true, card_singleton, one_mul]
  have hI : (Icc (-(n:ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  rw [prod_congr rfl (g := fun _ : Coeff => 2*n+1) (fun j hj => by
    rw [ite_eq_right (mem_erase.mp hj).1, hI]), prod_const]
  have h15 : (univ.erase ((0,0):Coeff)).card = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    norm_num [Coeff]
  rw [h15]

def point (w : Coeff → ℤ) : Mat ℤ := Matrix.of fun i j => w (i,j)

def base (B : Mat ℤ) (z : Coeff) : ℤ := B z.1 z.2 - B 0 0 * V z.1 z.2

theorem restore (B : Mat ℤ) : B 0 0 • V + point (base B) = B := by
  ext i j
  change B 0 0 * V i j + (B i j - B 0 0 * V i j) = B i j
  ring

theorem base_mem {B : Mat ℤ} {U : ℝ} (hb : ∀ i j, |(B i j : ℝ)| ≤ U) :
    base B ∈ corners ⌊2*U⌋₊ := by
  apply Fintype.mem_piFinset.mpr
  intro z
  split
  · subst z
    simp [base,V_coord]
  · have hV : |(V z.1 z.2 : ℝ)| ≤ 1 := by exact_mod_cast V_le z.1 z.2
    have hw : |(base B z : ℝ)| ≤ 2*U := by
      rw [base, Int.cast_sub, Int.cast_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, two_mul]
      exact add_le_add (hb _ _) ((mul_le_of_le_one_right (abs_nonneg _) hV).trans (hb _ _))
    have hn : (base B z).natAbs ≤ ⌊2*U⌋₊ :=
      Nat.le_floor (by simpa using hw)
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast hn

attribute [local irreducible] endpointDisc candidate

private theorem small_entry {B : Mat ℤ} {w : Coeff → ℤ} {r : ℝ}
    (hr : 0 ≤ r) (hw : base B = w) (h : |endpointDisc B| < r^24) :
    B 0 0 ∈ candidate (point w) r := by
  subst w
  apply candidate_mem (point (base B)) (B 0 0) hr
  rw [restore]
  exact h

/-- The 15 coordinates transverse to the direction V select a line.
On each line at most 24 small intervals meet the strict sublevel set. -/
theorem small_count (E : Finset (Mat ℤ)) {U r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ U)
    (hΔ : ∀ B ∈ E, |endpointDisc B| < r^24) :
    E.card ≤ 24 * ⌊2*r+1⌋₊ * (2 * ⌊2*U⌋₊ + 1)^15 := by
  rw [← card_corners]
  apply card_le_mul_card_image_of_maps_to (f:=base) (fun B hB => base_mem (hb B hB))
  intro w _
  refine le_trans ?_ (candidate_card (point w) r)
  apply card_le_card_of_injOn (fun B : Mat ℤ => B 0 0)
  · intro B hB
    have hm : B ∈ E ∧ base B = w := mem_filter.mp hB
    exact small_entry (B := B) (w := w) (r := r) hr hm.2 (hΔ B hm.1)
  · intro B hB C hC h
    have hw : base B = base C := (mem_filter.mp hB).2.trans (mem_filter.mp hC).2.symm
    change B 0 0 = C 0 0 at h
    exact (restore B).symm.trans (by rw [h,hw,restore])



theorem small_real (E : Finset (Mat ℤ)) {U r : ℝ} (hU : 1 ≤ U) (hr : 1 ≤ r)
    (hb : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ U)
    (hΔ : ∀ B ∈ E, |endpointDisc B| < r^24) :
    (E.card : ℝ) ≤ 72 * r * (5*U)^15 := by
  have hU' : 0 < U := by linarith
  have hr' : 0 < r := by linarith
  have h := Nat.cast_le (α:=ℝ) |>.mpr (small_count E hr'.le hb hΔ)
  push_cast at h
  refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · linarith [Nat.floor_le (by positivity : 0 ≤ 2*r+1)]
  · exact pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.floor_le (by positivity : 0 ≤ 2*U)]) _

theorem small_height (E : Finset (Mat ℤ)) {C H z τ : ℝ}
    (hC : 1 ≤ C) (hH : 1 ≤ H) (hτ : 0 ≤ τ) (hz : z ≤ 12)
    (hb : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ C * H^((1:ℝ)/2+4*τ))
    (hΔ : ∀ B ∈ E, |endpointDisc B| < H^(12-z)) :
    (E.card : ℝ) / H^8 ≤ 72 * (5*C)^15 * H^(60*τ - z/24) := by
  have hH' : 0 < H := by linarith
  let r := H^((1:ℝ)/2-z/24)
  have hr : 1 ≤ r := Real.one_le_rpow hH (by linarith)
  have hU : 1 ≤ C * H^((1:ℝ)/2+4*τ) :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hH (by linarith))
  have hr' : r^24 = H^(12-z) := by
    unfold r
    rw [← Real.rpow_mul_natCast hH'.le]
    congr 1
    ring
  apply (div_le_iff₀ (by positivity : 0 < H^8)).mpr
  refine (small_real E hU hr hb (by rw [hr']; exact hΔ)).trans_eq ?_
  unfold r
  rw [← mul_assoc (5:ℝ), mul_pow (5*C), ← Real.rpow_mul_natCast hH'.le]
  rw [show H^(8:ℕ) = H^(8:ℝ) by norm_cast, mul_assoc _ (H^(60*τ-z/24)),
    ← Real.rpow_add hH']
  rw [show 60*τ - z/24 + 8 = ((1:ℝ)/2-z/24) + ((1:ℝ)/2+4*τ)*↑(15:ℕ) by ring,
    Real.rpow_add hH']
  ring

end TwoMarked.Pencil

#print axioms TwoMarked.Pencil.small_height

