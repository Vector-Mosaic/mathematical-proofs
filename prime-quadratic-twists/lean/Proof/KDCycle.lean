import Mathlib

/-!
# The cyclic derivative and its descent cocycle

Write a translate in the cyclic quotient as an initial segment of
residues. The corrected summands have zero sum over a full cycle, so
their partial sums descend to the quotient. The derivative identity
comes from translating the indexed family itself. In particular it
does not require lifting a generator through the quotient map.
-/

namespace PrimeTwists.Descent.Cycle

variable {H A : Type*} [Group H] [AddCommGroup A] {n : ℕ}
  {σ : H →* Multiplicative (ZMod n)} {ρ : H →* Multiplicative (AddAut A)}
  {m k : ℕ} {a b : ℤ} {α : ZMod n → A} {Y : A}

/-- The cyclic derivative, with coefficient zero at the origin. -/
def beta [NeZero n] (α : ZMod n → A) : A :=
  ∑ i : ZMod n, i.val • α i

/-- The corrected initial segment associated to a group element. -/
def f (σ : H →* Multiplicative (ZMod n)) (k : ℕ) (b : ℤ)
    (α : ZMod n → A) (Y : A) (g : H) : A :=
  ∑ i ∈ Finset.range (σ g).toAdd.val, (k • α i - b • Y)

theorem f_apply (g : H) :
    f σ k b α Y g = ∑ i ∈ Finset.range (σ g).toAdd.val, (k • α i - b • Y) := rfl

theorem f_zero {g : H} (hg : σ g = 1) : f σ k b α Y g = 0 := by
  simp [f, hg]

theorem locallyConstant [TopologicalSpace H] (hσ : Continuous σ) :
    IsLocallyConstant (f σ k b α Y) :=
  (IsLocallyConstant.of_discrete (fun t : Multiplicative (ZMod n) =>
    ∑ i ∈ Finset.range t.toAdd.val, (k • α i - b • Y))).comp_continuous hσ

variable [NeZero n]

private theorem sum_cast (u : ZMod n → A) :
    ∑ i ∈ Finset.range n, u i = ∑ i : ZMod n, u i := by
  refine Finset.sum_bij (fun i _ => (i : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro i hi j hj h
    have he := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at he
  · exact fun i _ => ⟨i.val, Finset.mem_range.mpr (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩

private theorem partial_mod {u : ZMod n → A} (hu : ∑ i, u i = 0) (t : ℕ) :
    (∑ i ∈ Finset.range (t % n), u i) = ∑ i ∈ Finset.range t, u i := by
  have hper : Function.Periodic (fun j => ∑ i ∈ Finset.range j, u i) n := by
    intro j
    simp only [Nat.add_comm j n, Finset.sum_range_add, sum_cast u, hu, Nat.cast_add,
      ZMod.natCast_self, zero_add]
  have hm := hper.nat_mul (t / n) (t % n)
  rw [Nat.cast_id, Nat.mul_comm _ n, Nat.mod_add_div] at hm
  exact hm.symm

theorem cycle_sum (hn : n = m * k) (ha : a = (m : ℤ) * b) (hsum : ∑ i, α i = a • Y) :
    ∑ i, (k • α i - b • Y) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_nsmul, hsum, Finset.sum_const, Finset.card_univ,
    ZMod.card, ha, mul_smul, Nat.cast_smul_eq_nsmul, ← mul_smul, Nat.mul_comm k m,
    ← hn, sub_self]

/-- The full-cycle relation removes the carry in the sum of two residues. -/
theorem cocycle (hn : n = m * k) (ha : a = (m : ℤ) * b)
    (hα : ∀ g i, ρ g (α i) = α ((σ g).toAdd + i)) (hY : ∀ g, ρ g Y = Y)
    (hsum : ∑ i, α i = a • Y) (g h : H) :
    f σ k b α Y (g * h) = f σ k b α Y g + ρ g (f σ k b α Y h) := by
  simp only [f, map_mul, toAdd_mul, ZMod.val_add]
  rw [partial_mod (u := fun i => k • α i - b • Y) (cycle_sum hn ha hsum),
    Finset.sum_range_add, map_sum]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val, map_sub, map_nsmul, map_zsmul, hα, hY]

private theorem val_step (i : ZMod n) :
    i.val + 1 = (1 + i).val + (if 1 + i = 0 then n else 0) := by
  have h : ((i.val + 1 : ℕ) : ZMod n) = 1 + i := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, add_comm]
  rw [← h, ZMod.val_natCast]
  have hi := ZMod.val_lt i
  by_cases he : i.val + 1 = n
  · rw [he, Nat.mod_self, ZMod.natCast_self, ite_eq_left rfl, zero_add]
  · have hlt : i.val + 1 < n := by omega
    have hne : ((i.val + 1 : ℕ) : ZMod n) ≠ 0 := by
      intro hz
      have hz' := congrArg ZMod.val hz
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hz'
      omega
    rw [Nat.mod_eq_of_lt hlt, ite_eq_right hne, add_zero]

private theorem shifted_sum (u : ZMod n → A) (t : ZMod n) :
    ∑ i, u (t + i) = ∑ i, u i :=
  Equiv.sum_comp (Equiv.addLeft t) u

/-- The wrap from the last residue to zero contributes the extra n copies. -/
theorem beta_step (α : ZMod n → A) :
    beta (fun i => α (1 + i)) - beta α = n • α 0 - ∑ i, α i := by
  have step (i : ZMod n) : i.val • α (1 + i) + α (1 + i) =
      (1 + i).val • α (1 + i) + (if 1 + i = 0 then n • α (1 + i) else 0) := by
    rw [← succ_nsmul, val_step i, add_smul]
    split <;> simp
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => step i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, shifted_sum α,
    shifted_sum (fun i => i.val • α i),
    shifted_sum (fun i => if i = 0 then n • α i else 0)] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left] at h
  unfold beta
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

/-- Sum the one-step derivative identity along an arbitrary initial segment. -/
theorem beta_shift (α : ZMod n → A) (t : ℕ) :
    beta (fun i : ZMod n => α ((t : ZMod n) + i)) - beta α =
      ∑ j ∈ Finset.range t, (n • α j - ∑ i, α i) := by
  let B (j : ℕ) := beta (fun i : ZMod n => α ((j : ZMod n) + i))
  have hstep (j : ℕ) : B (j + 1) - B j = n • α j - ∑ i, α i := by
    simpa only [B, Nat.cast_add, Nat.cast_one, add_assoc, add_zero, shifted_sum] using
      beta_step (fun i : ZMod n => α ((j : ZMod n) + i))
  simp_rw [← hstep, Finset.sum_range_sub]
  simp only [B, Nat.cast_zero, zero_add]

/-- The multiple of the explicit cocycle is the coboundary of the derivative.
The formula uses only translations of the family and its trace relation. -/
theorem coboundary (hn : n = m * k) (ha : a = (m : ℤ) * b)
    (hα : ∀ g i, ρ g (α i) = α ((σ g).toAdd + i)) (hsum : ∑ i, α i = a • Y) (g : H) :
    m • f σ k b α Y g = ρ g (beta α) - beta α := by
  have hβ : ρ g (beta α) = beta (fun i : ZMod n => α (((σ g).toAdd.val : ZMod n) + i)) := by
    simp only [beta, map_sum, map_nsmul, hα, ZMod.natCast_zmod_val]
  rw [hβ, beta_shift α (σ g).toAdd.val, f, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_sub, ← mul_smul, ← hn, hsum, ha, mul_smul, Nat.cast_smul_eq_nsmul]

#print axioms beta
#print axioms f
#print axioms f_apply
#print axioms f_zero
#print axioms locallyConstant
#print axioms cycle_sum
#print axioms cocycle
#print axioms beta_step
#print axioms beta_shift
#print axioms coboundary

end PrimeTwists.Descent.Cycle
