import OrdinaryAlgebra

/-!
# Spacing and counting on one row

At most four residues of b modulo p occur. Outside the exceptional rows, two
square roots of the discriminant in the same residue class differ by a
multiple of p², which gains the second power in the sieve.
-/

noncomputable section
namespace TwoMarked.Ordinary
open Finset Polynomial

theorem remainder (a b r s c : ℤ) :
    (c-b)^2 ∣ discr a c r s - discr a b r s - (c-b)*deriv a b r s := by
  refine ⟨-27*(c^2 + 2*b*c + 3*b^2) + a^3*(c+2*b) + zc a (u r s) (v r s), ?_⟩
  rw [discr_quartic, discr_quartic]
  unfold quartic deriv slope
  ring

theorem lift_spacing {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {a b r s c : ℤ}
    (hb : (p:ℤ)^2 ∣ discr a b r s) (hc : (p:ℤ)^2 ∣ discr a c r s)
    (he : ¬(p:ℤ) ∣ exceptional a r s) (heq : (p:ℤ) ∣ c-b) :
    (p:ℤ)^2 ∣ c-b := by
  have hd : ¬(p:ℤ) ∣ deriv a b r s :=
    fun h => he (dvd_exceptional hp h3 ((dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)).trans hb) h)
  have hr := (pow_dvd_pow_of_dvd heq 2).trans (remainder a b r s c)
  have hh : (p:ℤ)^2 ∣ (c-b)*deriv a b r s := by
    have h := dvd_sub (dvd_sub hc hb) hr
    rwa [sub_sub_cancel] at h
  obtain ⟨k,hk⟩ := heq
  rw [hk, mul_assoc, pow_two] at hh
  have hm := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) hh
  have hd' := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hm).resolve_right hd
  rw [hk, pow_two]
  exact mul_dvd_mul_left _ hd'

private theorem lead_slice (a u v : ℤ) : (Singular.slice a u v).leadingCoeff = -27 := by
  unfold Singular.slice
  rw [leadingCoeff_add_of_degree_lt', leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  apply degree_lt_degree
  rw [natDegree_C_mul (by norm_num : (-27 : ℤ) ≠ 0), natDegree_X_pow]
  suffices h : _ ≤ 3 from Nat.lt_succ_of_le h
  compute_degree!

theorem residue_bound {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {a r s : ℤ}
    (B : Finset ℤ) (hB : ∀ b ∈ B, (p:ℤ) ∣ discr a b r s) :
    (B.image (fun b : ℤ => (b:ZMod p))).card ≤ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let g := Singular.slice a (u r s) (v r s)
  let f := g.map (Int.castRingHom (ZMod p))
  have hn : (Int.castRingHom (ZMod p)) g.leadingCoeff ≠ 0 := by
    rw [show g.leadingCoeff = -27 from lead_slice .., Int.coe_castRingHom, ne_eq, zmod_zero,
      Int.dvd_neg]
    exact not_dvd_27 hp h3
  have hf : f ≠ 0 := by
    intro h
    have he : f.leadingCoeff = _ := leadingCoeff_map_of_leadingCoeff_ne_zero _ hn
    rw [h, leadingCoeff_zero] at he
    exact hn he.symm
  have hd : f.natDegree ≤ 4 := natDegree_map_le.trans (Singular.degree_slice ..).le
  refine (card_le_card (t := f.roots.toFinset) ?_).trans
    (f.roots.toFinset_card_le.trans ((card_roots' f).trans hd))
  intro t ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  rw [Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
  change Polynomial.eval ((Int.castRingHom (ZMod p)) b) (g.map _) = 0
  rw [eval_map_apply, Int.coe_castRingHom, zmod_zero]
  rw [show g.eval b = discr a b r s from Singular.eval_slice a b r s]
  exact hB b hb

theorem spacing_count {q C : ℕ} (B : Finset ℤ) (hc : B ⊆ box C)
    (h : ∀ b ∈ B, ∀ c ∈ B, (q:ℤ) ∣ c-b) :
    B.card ≤ 2*C/q + 1 := by
  rcases B.eq_empty_or_nonempty with he | he
  · simp [he]
  let z := B.min' he
  have hz : z ∈ B := B.min'_mem he
  have hl : ∀ b ∈ B, z ≤ b := fun b hb => B.min'_le b hb
  have hm : ∀ b ∈ B, q ∣ (b-z).toNat := by
    intro b hb
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hl b hb))]
    exact h z hz b hb
  rw [← card_range (2*C/q + 1)]
  apply card_le_card_of_injOn (fun b => (b-z).toNat / q)
  · intro b hb
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    have h1 := mem_box.mp (hc hb)
    have h2 := mem_box.mp (hc hz)
    omega
  · intro b hb c hc' heq
    have e := congrArg (q * ·) heq
    dsimp at e
    rw [Nat.mul_div_cancel' (hm b hb), Nat.mul_div_cancel' (hm c hc')] at e
    have h1 := hl b hb
    have h2 := hl c hc'
    omega

theorem row_count {p q C : ℕ} (hp : p.Prime) (h3 : 3 < p) {a r s : ℤ}
    (B : Finset ℤ) (hc : B ⊆ box C) (hB : ∀ b ∈ B, (p:ℤ) ∣ discr a b r s)
    (hsep : ∀ b ∈ B, ∀ c ∈ B, (p:ℤ) ∣ c-b → (q:ℤ) ∣ c-b) :
    (B.card : ℝ) ≤ 4 * (2*(C:ℝ) / (q:ℝ) + 1) := by
  let f := fun b : ℤ => (b : ZMod p)
  have ha : Set.MapsTo f (B : Set ℤ) (B.image f : Set _) :=
    fun _ hb => mem_image_of_mem _ hb
  have hle : B.card ≤ 4 * (2*C/q + 1) := by
    rw [card_eq_sum_card_fiberwise ha]
    refine le_trans (sum_le_card_nsmul _ _ (2*C/q+1) ?_) ?_
    · intro t _
      apply spacing_count _ ((filter_subset _ _).trans hc)
      intro b hb c hc'
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      obtain ⟨hc1,hc2⟩ := mem_filter.mp hc'
      exact hsep b hb1 c hc1 ((ZMod.intCast_eq_intCast_iff_dvd_sub b c p).mp (hb2.trans hc2.symm))
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (residue_bound hp h3 B hB)
  have hle' := Nat.cast_le (α := ℝ) |>.mpr hle
  refine hle'.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by simpa using
    (Nat.cast_div_le (m := 2*C) (n := q) (α := ℝ))) _) (by norm_num)

end TwoMarked.Ordinary
