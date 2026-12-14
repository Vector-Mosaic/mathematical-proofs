import KDCycle
import KDTransfer

/-!
# Transfer of the cyclic derivative with a quadratic sign

A lift of a coset acts through the same sign on the cyclic parameter
and on the images of the translated coefficients. After reduction the
corrected coefficient is killed by m, hence by n. This makes the choice
of residue representative immaterial, and the two signs cancel.
-/

namespace PrimeTwists.Descent

variable {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
  {n m k : ℕ} {a b : ℤ}

/-- The correction used in the cyclic cocycle is m-torsion after reduction. -/
theorem derivative_torsion {V W : B} (hn : n = m * k) (ha : a = (m : ℤ) * b)
    (htrace : n • V = a • W) : m • (k • V - b • W) = 0 := by
  rw [smul_sub, ← mul_smul, ← hn, htrace, ha, mul_smul, Nat.cast_smul_eq_nsmul, sub_self]

variable [NeZero n]

/-- Multiplication by a residue on an m-torsion point factors through Z/nZ.
The sign on the residue cancels the sign on the point. -/
theorem signed_residue_smul {W : B} (hn : n = m * k) (hW : m • W = 0)
    (e : ℤˣ) (x : ZMod n) :
    ((e : ℤ) • x).val • ((e : ℤ) • W) = x.val • W := by
  have hkill : zmultiplesHom B W (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply, Nat.cast_smul_eq_nsmul, hn, Nat.mul_comm, mul_smul,
      hW, smul_zero]
  let L := ZMod.lift n ⟨zmultiplesHom B W, hkill⟩
  have hL (z : ZMod n) : L z = z.val • W := by
    have ht := ZMod.lift_coe n ⟨zmultiplesHom B W, hkill⟩ (z.val : ℤ)
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, zmultiplesHom_apply,
      Nat.cast_smul_eq_nsmul] using ht
  rw [smul_comm, ← hL, map_zsmul, ← mul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul, hL]

/-- The translated reduction relation at the identity already supplies
the reduced trace relation. -/
theorem derived_trace {ρ : G →* Multiplicative (AddAut A)} {χ : G →* ℤˣ}
    {α : ZMod n → A} {Y : A} {r : A →+ B} {V : B} (hsum : ∑ i, α i = a • Y)
    (hV : ∀ t i, r (ρ t (α i)) = (χ t : ℤ) • V) : n • V = a • r Y := by
  have h0 (i : ZMod n) : r (α i) = V := by
    have hh := hV 1 i
    rw [map_one ρ, map_one χ, Units.val_one, one_smul] at hh
    exact hh
  simpa only [map_sum, map_zsmul, h0, Finset.sum_const, Finset.card_univ, ZMod.card] using
    congrArg r hsum

variable (H : Subgroup G) [H.Normal]

section Transfer

variable [Fintype (G ⧸ H)] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Transfer retaining the exact formula for the restriction to H. -/
theorem derived_transfer (ho : IsOpen (H : Set G)) (ρ : G →* Multiplicative (AddAut A))
    (σ : H →* Multiplicative (ZMod n)) (hσ : IsLocallyConstant σ)
    (α : ZMod n → A) (Y : A)
    (hα : ∀ (h : H) i, ρ h (α i) = α ((σ h).toAdd + i))
    (hfix : ∀ h : H, ρ h Y = Y)
    (hn : n = m * k) (ha : a = (m : ℤ) * b) (hsum : ∑ i, α i = a • Y) :
    ∃ (F : G → A) (β : A), IsLocallyConstant F ∧
      (∀ x y : G, F (x * y) = F x + ρ x (F y)) ∧
      (∀ x : G, m • F x = ρ x β - β) ∧
      ∀ h : H, F h = ∑ t : G ⧸ H, ρ t.out (Cycle.f σ k b α Y (transferConj H t h)) := by
  exact transfer_cocycle H ho ρ (Cycle.f σ k b α Y)
    (Cycle.locallyConstant hσ.continuous)
    (Cycle.cocycle (ρ := ρ.comp H.subtype) hn ha hα hfix hsum)
    m (Cycle.beta α) (Cycle.coboundary (ρ := ρ.comp H.subtype) hn ha hα hsum)

end Transfer

section Restriction

variable (ρ : G →* Multiplicative (AddAut A)) (χ : G →* ℤˣ)
  (σ : H →* Multiplicative (ZMod n))
  (hsign : ∀ (t : G) (h : H),
    (σ ⟨t⁻¹ * (h : G) * t, (inferInstance : H.Normal).conj_mem' _ h.property _⟩).toAdd =
      (χ t : ℤ) • (σ h).toAdd)
  (α : ZMod n → A) (Y : A)
  (hY : ∀ t, ρ t Y = (χ t : ℤ) • Y)
  (r : A →+ B) (V : B) (hV : ∀ t i, r (ρ t (α i)) = (χ t : ℤ) • V)

include hsign hY hV in
/-- Every term in the transferred restriction has the same reduction. -/
theorem derived_term (hn : n = m * k) (ha : a = (m : ℤ) * b)
    (htrace : n • V = a • r Y) (t : G ⧸ H) (h : H) :
    r (ρ t.out (Cycle.f σ k b α Y (transferConj H t h))) =
      (σ h).toAdd.val • (k • V - b • r Y) := by
  have hd := derivative_torsion hn ha htrace
  have hc : (σ (transferConj H t h)).toAdd = (χ t.out : ℤ) • (σ h).toAdd := hsign t.out h
  rw [Cycle.f_apply, map_sum, map_sum, hc, ← signed_residue_smul hn hd (χ t.out)]
  simp only [map_sub, map_nsmul, map_zsmul, hV, hY, Finset.sum_const, Finset.card_range]
  rw [smul_sub (χ t.out : ℤ), smul_comm (χ t.out : ℤ) k, smul_comm (χ t.out : ℤ) b]

end Restriction

variable [Fintype (G ⧸ H)] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The descended cocycle, its coboundary after multiplication by m,
its vanishing on the kernel, and its exact reduction on H. -/
theorem derived_cocycle (ho : IsOpen (H : Set G))
    (ρ : G →* Multiplicative (AddAut A)) (χ : G →* ℤˣ) (hχ : ∀ h : H, χ h = 1)
    (σ : H →* Multiplicative (ZMod n)) (hσ : IsLocallyConstant σ)
    (hsign : ∀ (t : G) (h : H),
      (σ ⟨t⁻¹ * (h : G) * t, (inferInstance : H.Normal).conj_mem' _ h.property _⟩).toAdd =
        (χ t : ℤ) • (σ h).toAdd)
    (α : ZMod n → A) (Y : A)
    (hα : ∀ (h : H) i, ρ h (α i) = α ((σ h).toAdd + i))
    (hY : ∀ t, ρ t Y = (χ t : ℤ) • Y)
    (hn : n = m * k) (ha : a = (m : ℤ) * b) (hsum : ∑ i, α i = a • Y)
    (r : A →+ B) (V : B) (hV : ∀ t i, r (ρ t (α i)) = (χ t : ℤ) • V)
    (htrace : n • V = a • r Y) :
    ∃ (F : G → A) (β : A), IsLocallyConstant F ∧
      (∀ x y : G, F (x * y) = F x + ρ x (F y)) ∧
      (∀ x : G, m • F x = ρ x β - β) ∧
      (∀ h : H, σ h = 1 → F h = 0) ∧
      (∀ h : H, r (F h) = H.index • ((σ h).toAdd.val • (k • V - b • r Y))) := by
  have hfix (h : H) : ρ h Y = Y := by rw [hY, hχ, Units.val_one, one_smul]
  obtain ⟨F, β, hl, hf, hm, he⟩ := derived_transfer H ho ρ σ hσ α Y hα hfix hn ha hsum
  refine ⟨F, β, hl, hf, hm, ?_, ?_⟩
  · intro h hh
    rw [he]
    apply Finset.sum_eq_zero
    intro t _
    have ht : σ (transferConj H t h) = 1 := by
      change (σ (transferConj H t h)).toAdd = 0
      exact (hsign t.out h).trans (by rw [hh, toAdd_one, smul_zero])
    rw [Cycle.f_zero ht, map_zero]
  · intro h
    rw [he, map_sum]
    simp only [derived_term H ρ χ σ hsign α Y hY r V hV hn ha htrace, Finset.sum_const,
      Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

#print axioms derivative_torsion
#print axioms derived_trace
#print axioms signed_residue_smul
#print axioms derived_transfer
#print axioms derived_term
#print axioms derived_cocycle

end PrimeTwists.Descent
