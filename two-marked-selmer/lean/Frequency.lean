import FrequencyVolume

/-! # Frequencies of fixed congruence classes

Translating a single nonsingular residue class by all offsets injects it, with
multiplicity M^4, into a slightly larger raw box. The total deficit in these
upper bounds is negligible, so each upper bound is asymptotically sharp. -/

noncomputable section
open Finset Filter Topology
namespace TwoMarked.Frequency

variable {M : ℕ} [NeZero M]

/-- Translation by residues represented in [0,M). -/
private def shift (x : Label) (v : Residues M) : Label :=
  (x.1 + v.1.val, x.2.1 + v.2.1.val, x.2.2.1 + v.2.2.1.val, x.2.2.2 + v.2.2.2.val)

private theorem residue_shift (x : Label) (v : Residues M) :
    residue M (shift x v) = residue M x + v := by
  ext <;> simp [residue, shift]

omit [NeZero M] in
private theorem shift_injective (v : Residues M) :
    Function.Injective (fun x => shift x v) := by
  intro x y h
  simpa only [shift, Prod.mk.injEq, add_left_inj, Prod.ext_iff] using h

private theorem shift_raw {H : ℕ} {x : Label} (hx : x ∈ raw H) (v : Residues M) :
    shift x v ∈ raw (H + 2*M) := by
  obtain ⟨ha,hb,hr,hs,hw⟩ := mem_raw.mp hx
  have h2 : H^2 + 2*M ≤ (H + 2*M)^2 := by
    have := Nat.le_self_pow (show 2 ≠ 0 by decide) (2*M)
    nlinarith
  have h3 : H^3 + M ≤ (H + 2*M)^3 := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) (2*M)
    nlinarith [Nat.zero_le (H^2*M), Nat.zero_le (H*M^2)]
  have hv1 := ZMod.val_lt v.1
  have hv2 := ZMod.val_lt v.2.1
  have hv3 := ZMod.val_lt v.2.2.1
  have hv4 := ZMod.val_lt v.2.2.2
  rw [mem_raw]
  dsimp [shift, third] at *
  omega

/-- The image can include singular equations, so the right side uses the raw box. -/
theorem translates_le_raw (N : ℕ) (u : Residues M) :
    (((below Set.univ N).filter (fun x => residue M x = u)).card * M^4) ≤
      (raw (Nat.nthRoot 12 N + (1+2*M))).card := by
  rw [← cardinal_residues M, ← card_univ, ← card_product, ← Nat.add_assoc]
  apply card_le_card_of_injOn (fun p : Label × Residues M => shift p.1 p.2)
  · rintro ⟨x,v⟩ h
    exact shift_raw (below_subset_raw N (mem_filter.mp (mem_product.mp h).1).1) v
  · rintro ⟨x,v⟩ hx ⟨y,w⟩ hy hxy
    have hx' := (mem_filter.mp (mem_product.mp hx).1).2
    have hy' := (mem_filter.mp (mem_product.mp hy).1).2
    have h : shift x v = shift y w := hxy
    have he := congrArg (residue M) h
    rw [residue_shift, residue_shift, hx', hy'] at he
    have hvw : v = w := add_left_cancel he
    subst w
    rw [shift_injective v h]

/-- Sum of the deficits against a common upper bound. -/
theorem deficit_le {α β : Type} [Fintype β] [DecidableEq β]
    (s : Finset α) (r : α → β) (D U : ℝ) (b : β)
    (h : ∀ i, ((s.filter (fun x => r x = i)).card : ℝ) * D ≤ U) :
    U - ((s.filter (fun x => r x = b)).card : ℝ) * D ≤
      (Fintype.card β : ℝ) * U - (s.card : ℝ) * D := by
  have hs : ∑ i : β, ((s.filter (fun x => r x = i)).card : ℝ) = s.card := by
    have hm : Set.MapsTo r (s : Set α) ((univ : Finset β) : Set β) :=
      fun _ _ => mem_univ _
    exact_mod_cast (card_eq_sum_card_fiberwise hm).symm
  have hp := single_le_sum (s := (univ : Finset β))
    (f := fun i => U - ((s.filter (fun x => r x = i)).card : ℝ) * D)
    (fun i _ => sub_nonneg.mpr (h i)) (mem_univ b)
  rwa [sum_sub_distrib, ← sum_mul, hs, sum_const, card_univ, nsmul_eq_mul] at hp


private theorem scaled_count (u : Residues M) :
    Tendsto (fun N =>
      ((((below Set.univ N).filter (fun x => residue M x = u)).card : ℝ) * (M:ℝ)^4) /
      (Nat.nthRoot 12 N : ℝ)^8) atTop (𝓝 12) := by
  have hi := shifted_limit (1+2*M)
  have hlo := hi.sub ((hi.sub tendsto_volume).const_mul ((M:ℝ)^4))
  rw [sub_self, mul_zero, sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hi ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    rw [← sub_div, ← mul_div_assoc, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := deficit_le (below Set.univ N) (residue M) ((M:ℝ)^4)
      (↑(raw (Nat.nthRoot 12 N + (1+2*M))).card : ℝ) u
      (fun i => by exact_mod_cast translates_le_raw N i)
    rw [cardinal_residues, Nat.cast_pow] at h
    linarith only [h]
  · refine Eventually.of_forall fun N => ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast translates_le_raw N u) (by positivity)

variable (M) in
/-- Relative frequency among all nonsingular labels for a single residue vector. -/
theorem tendsto_residue (u : Residues M) :
    Tendsto (fun N =>
      (((below Set.univ N).filter (fun x => residue M x = u)).card : ℝ) /
      (below Set.univ N).card) atTop (𝓝 (1 / (M:ℝ)^4)) := by
  have ht := (scaled_count u).div tendsto_volume (by norm_num)
  rw [div_self (by norm_num : (12:ℝ) ≠ 0)] at ht
  apply (ht.div_const ((M:ℝ)^4)).congr'
  filter_upwards [root_atTop.eventually (eventually_gt_atTop 0)] with N hN
  have hpos : (Nat.nthRoot 12 N : ℝ) ^ 8 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  have hm : (M:ℝ)^4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [Pi.div_apply, div_div_div_cancel_right₀ hpos, div_right_comm, mul_div_cancel_right₀ _ hm]

variable (M) in
/-- Relative frequency for every fixed union of residue vectors. -/
theorem tendsto_union (U : Finset (Residues M)) :
    Tendsto (fun N =>
      (((below Set.univ N).filter (fun x => residue M x ∈ U)).card : ℝ) /
      (below Set.univ N).card) atTop (𝓝 ((U.card:ℝ) / (M:ℝ)^4)) := by
  have h := tendsto_finsetSum U (fun u _ => tendsto_residue M u)
  simp only [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at h
  apply h.congr
  intro N
  rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

end TwoMarked.Frequency

#print axioms TwoMarked.Frequency.tendsto_residue
#print axioms TwoMarked.Frequency.tendsto_union
