module

public import PrimeTwists.ScalarMixing

@[expose] public section

/-!
# Bounded index from independent kernel translations

Two independent translations suffice to bound the indices at every finite
level. Their determinant times the integral lattice lies in their span.
Taking residues of both coordinates gives an explicit uniform bound.
-/

noncomputable section

namespace PrimeTwists.Kummer

open Matrix

variable {G : Type*} [Group G]

/-- A quotient of the finite plane killed by N has at most N² elements. -/
theorem index_le_of_nsmul_mem {j N : ℕ} (H : AddSubgroup (V j)) (hN : 0 < N)
    (h : ∀ u : V j, N • u ∈ H) : H.index ≤ N ^ 2 := by
  let lift (r : Fin 2 → Fin N) : V j := fun i => ((r i).val : ZMod (2 ^ j))
  let π := QuotientAddGroup.mk' H
  have hπ : Function.Surjective (fun r => π (lift r)) := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    let r : Fin 2 → Fin N := fun i => ⟨(u i).val % N, Nat.mod_lt _ hN⟩
    let w : V j := fun i => (((u i).val / N : ℕ) : ZMod (2 ^ j))
    have hu : u = lift r + N • w := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      simp only [lift, r, w]
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    have hz : π (N • w) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (h w)
    refine ⟨r, ?_⟩
    change π (lift r) = π u
    rw [hu, map_add, hz, add_zero]
  rw [AddSubgroup.index_eq_card]
  exact (Nat.card_le_card_of_surjective _ hπ).trans (by rw [Nat.card_pi]; simp)

private theorem smul_mem_mod {j : ℕ} {H : AddSubgroup (V j)} {x : V j}
    (hx : x ∈ H) (a : ZMod (2 ^ j)) : a • x ∈ H := by
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ j)), ZMod.natCast_zmod_val]
    using H.nsmul_mem hx a.val

private theorem det_smul_mem {j : ℕ} {H : AddSubgroup (V j)} {v w : V j}
    (hv : v ∈ H) (hw : w ∈ H) (x : V j) :
    (v 0 * w 1 - v 1 * w 0) • x ∈ H := by
  have he : (v 0 * w 1 - v 1 * w 0) • x =
      (w 1 * x 0 - w 0 * x 1) • v + (v 0 * x 1 - v 1 * x 0) • w := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [he]
  exact H.add_mem (smul_mem_mod hv _) (smul_mem_mod hw _)

/-- The determinant of two integral lifts bounds the index at every level.
Its unit factor acts invertibly, including when the vectors coincide modulo two. -/
theorem index_le_of_independent {j : ℕ} (H : AddSubgroup (V j)) {v w : T}
    (hv : red j v ∈ H) (hw : red j w ∈ H)
    (hd : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    H.index ≤ (2 ^ (v 0 * w 1 - v 1 * w 0).valuation) ^ 2 := by
  let d := v 0 * w 1 - v 1 * w 0
  let N := 2 ^ d.valuation
  let ε := PadicInt.unitCoeff hd
  have hf : d = (ε : ℤ_[2]) * (2 : ℤ_[2]) ^ d.valuation := by
    simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec hd
  have he : (↑(ε⁻¹) : ℤ_[2]) * d = (N : ℤ_[2]) := by
    rw [hf, ← mul_assoc, Units.inv_mul, one_mul]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  apply index_le_of_nsmul_mem (N := N) H (by unfold N; positivity)
  intro x
  have hdx : PadicInt.toZModPow j d • x ∈ H := by
    rw [show d = v 0 * w 1 - v 1 * w 0 from rfl, map_sub, map_mul, map_mul]
    exact det_smul_mem hv hw x
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ j)), ← map_natCast (PadicInt.toZModPow j),
    ← he, map_mul, mul_smul]
  exact smul_mem_mod hdx _

namespace Action

variable (A : Action G)

/-- Conjugating a pure translation applies the linear action to its vector. -/
theorem conjugate_translation {g : G} (hg : A.ρ g = 1) (h : G) :
    A.ρ (h * g * h⁻¹) = 1 ∧ A.z (h * g * h⁻¹) = A.ρ h *ᵥ A.z g := by
  constructor
  · rw [map_mul, map_mul, hg, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · have hz := A.cocycle h h⁻¹
    rw [mul_inv_cancel, A.z_one] at hz
    rw [A.cocycle, A.cocycle, map_mul, hg, mul_one, add_right_comm, ← hz, zero_add]

theorem red_mem_translations {g : G} (hg : A.ρ g = 1) (j : ℕ) :
    red j (A.z g) ∈ A.translations j := by
  refine ⟨g, ?_, rfl⟩
  change redMat j (A.ρ g) = 1
  rw [hg, map_one]

/-- Two independent translations in the kernel of the integral representation
give one bound for all finite translation indices. -/
theorem bound_of_two_translations {g k : G} (hg : A.ρ g = 1) (hk : A.ρ k = 1)
    (hd : A.z g 0 * A.z k 1 - A.z g 1 * A.z k 0 ≠ 0) : A.BoundedIndex :=
  ⟨_, fun j => index_le_of_independent (A.translations j)
    (A.red_mem_translations hg j) (A.red_mem_translations hk j) hd⟩

/-- One nonzero translation and mixing suffice. -/
theorem bound_of_mixing (hmix : Mixing A.ρ)
    (ht : ∃ g : G, A.ρ g = 1 ∧ A.z g ≠ 0) : A.BoundedIndex := by
  obtain ⟨g, hg, hv⟩ := ht
  obtain ⟨h, hd⟩ := hmix (A.z g) hv
  obtain ⟨hk, hz⟩ := A.conjugate_translation hg h
  apply A.bound_of_two_translations hg hk
  rw [hz]
  exact hd

end Action

#print axioms index_le_of_independent
#print axioms Action.bound_of_mixing

end PrimeTwists.Kummer
