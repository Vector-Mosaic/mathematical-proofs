import QRGrid
import KDDerive

/-!
# The first derivative for a rational centre

The sign on the Galois action cancels the sign of the rotation after
reduction. The explicit transfer sum records the division point used to
make the cocycle torsion-valued, for comparison with the second derivative.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {p : ℕ}

/-- The geometric action on points as a monoid homomorphism. -/
def plainAction (E : ShortCurve) :
    GQ →* Multiplicative (AddAut (Tate.Points E.model)) where
  toFun g := Multiplicative.ofAdd (Tate.act E.model g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext X
    exact WeierstrassCurve.Affine.Point.map_id X
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext X
    exact Tate.act_mul E.model g h X

/-- The derivative transferred with a quadratic character. -/
def firstSum (H : Subgroup GQ) [H.Normal] [Fintype (GQ ⧸ H)] (χ : GQ →* ℤˣ)
    (α : ZMod (p+1) → Tate.Points E.model) : Tate.Points E.model :=
  ∑ u : GQ ⧸ H, (χ u.out : ℤ) • Tate.act E.model u.out (Cycle.beta α)

private def signEquiv {A : Type} [AddCommGroup A] (e : ℤˣ) : AddAut A where
  toFun X := (e : ℤ) • X
  invFun X := (e : ℤ) • X
  left_inv X := by simp only [← mul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  right_inv X := by simp only [← mul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  map_add' _ _ := smul_add _ _ _

/-- The geometric Galois action twisted by a quadratic character. -/
def signedAction (E : ShortCurve) (χ : GQ →* ℤˣ) :
    GQ →* Multiplicative (AddAut (Tate.Points E.model)) where
  toFun g := Multiplicative.ofAdd ((Tate.act E.model g).trans (signEquiv (χ g)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext X
    change (χ 1 : ℤ) • Tate.act E.model 1 X = X
    rw [map_one χ, Units.val_one, one_smul]
    exact WeierstrassCurve.Affine.Point.map_id X
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext X
    change (χ (g * h) : ℤ) • Tate.act E.model (g * h) X =
      (χ g : ℤ) • Tate.act E.model g ((χ h : ℤ) • Tate.act E.model h X)
    rw [Tate.act_mul, map_zsmul, ← mul_smul, ← Units.val_mul, map_mul]

theorem signedAction_apply (χ : GQ →* ℤˣ) (g : GQ) (P : Tate.Points E.model) :
    (signedAction E χ g).toAdd P = (χ g : ℤ) • Tate.act E.model g P := rfl

private theorem character_lc {H : Subgroup GQ} (ho : IsOpen (H : Set GQ))
    {χ : GQ →* ℤˣ} (hχ : ∀ h : H, χ h = 1) : IsLocallyConstant χ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have he := (ho.preimage (continuous_const.mul continuous_id :
    Continuous (fun y : GQ => x⁻¹ * y))).eventually_mem
      (show x⁻¹ * x ∈ H by rw [inv_mul_cancel]; exact H.one_mem)
  filter_upwards [he] with y h
  have hh : χ (x⁻¹ * y) = 1 := hχ ⟨_, h⟩
  rw [map_mul, map_inv, inv_mul_eq_one] at hh
  exact hh.symm

variable [Fact p.Prime]

private theorem signed_adjust {H : Subgroup GQ} (ho : IsOpen (H : Set GQ))
    {χ : GQ →* ℤˣ} (hχ : ∀ h : H, χ h = 1)
    {m : ℕ} (hm : 0 < m) (w : GQ → Tate.Points E.model) (hw : IsLocallyConstant w)
    (hc : ∀ x y, w (x * y) = w x + (signedAction E χ x).toAdd (w y))
    (A : Tate.Points E.model)
    (hA : ∀ g, m • w g = (signedAction E χ g).toAdd A - A) :
    ∃ (z : GQ → Tate.Points E.model) (U : Tate.Points E.model), IsLocallyConstant z ∧
      (∀ x y, z (x * y) = z x + (signedAction E χ x).toAdd (z y)) ∧
      (∀ g, m • z g = 0) ∧ m • U = A ∧
      ∀ h : H, z h = w h - (Tate.act E.model h U - U) := by
  obtain ⟨U, hu⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective (Nat.cast_ne_zero.mpr hm.ne') A
  change m • U = A at hu
  let ρ := signedAction E χ
  have hρ : IsLocallyConstant fun g => (ρ g).toAdd U - U :=
    (character_lc ho hχ).comp₂ (Tate.act_locallyConstant E.model U)
      (fun e t => (e : ℤ) • t - U)
  refine ⟨fun g => w g - ((ρ g).toAdd U - U), U, hw.sub hρ, ?_, ?_, hu, ?_⟩
  · intro x y
    have hcomp : (ρ (x * y)).toAdd U = (ρ x).toAdd ((ρ y).toAdd U) := by
      rw [map_mul]
      rfl
    simp only [hc, hcomp, map_sub, ρ]
    abel
  · intro g
    rw [nsmul_sub, hA, nsmul_sub, ← map_nsmul, hu, sub_self]
  · intro h
    simp only [ρ, signedAction_apply, hχ, Units.val_one, one_smul]

/-- The first derivative cocycle of a rational centre, its dividing point,
the restriction to the kernel of the rotation, and its reduction on inertia. -/
theorem first_derivative (H : Subgroup GQ) [H.Normal] [Fintype (GQ ⧸ H)]
    (ho : IsOpen (H : Set GQ)) (χ : GQ →* ℤˣ) (hχ : ∀ h : H, χ h = 1)
    (s : Fibre E p) (hi : UnramRed s) (δ : H →* Multiplicative (ZMod (p+1)))
    (hd : Rotation H χ p δ) (Y : Tate.Points E.model)
    (hy : ∀ g : GQ, Tate.act E.model g Y = Y)
    (α : ZMod (p+1) → Tate.Points E.model) (hr : RowAt s δ Y α)
    {m k : ℕ} {b : ℤ} (hm : 0 < m) (hn : p+1 = m*k) (ha : fibreTrace s = (m : ℤ)*b) :
    ∃ (z : GQ → Tate.Points E.model) (U : Tate.Points E.model), IsLocallyConstant z ∧
      (∀ x y, z (x*y) = z x + (χ x : ℤ) • Tate.act E.model x (z y)) ∧
      (∀ g, m • z g = 0) ∧ m • U = firstSum H χ α ∧
      (∀ h : H, δ h = 1 → z h = U - Tate.act E.model h U) ∧
      (∀ h : H, δ h = 1 → Tate.act E.model h (firstSum H χ α) = firstSum H χ α) ∧
      ∀ ι : H, Inr p ι →
        s.red (z ι) = H.index • ((δ ι).toAdd.val • (k • s.F (s.red Y) - b • s.red Y)) := by
  let ρ := signedAction E χ
  have hY (g : GQ) : (ρ g).toAdd Y = (χ g : ℤ) • Y := by
    rw [show ρ = signedAction E χ from rfl, signedAction_apply, hy]
  have hα (h : H) (i) : (ρ h).toAdd (α i) = α ((δ h).toAdd + i) := by
    simp only [ρ, signedAction_apply, hχ, Units.val_one, one_smul, hr.1]
  have hfix (h : H) : (ρ h).toAdd Y = Y := by rw [hY, hχ, Units.val_one, one_smul]
  have hv (g : GQ) (i) :
      s.red ((ρ g).toAdd (α i)) = (χ g : ℤ) • s.F (s.red Y) := by
    simp only [ρ, signedAction_apply, map_zsmul, hr.2.2, hy]
  have htrace := derived_trace (ρ := ρ) (χ := χ) (r := s.red) hr.2.1 hv
  obtain ⟨w, hw, hc, hwA, he⟩ := transfer_cocycle_explicit H ho ρ (Cycle.f δ k b α Y)
    (Cycle.locallyConstant hd.1.continuous)
    (Cycle.cocycle (ρ := ρ.comp H.subtype) hn ha hα hfix hr.2.1)
    m (Cycle.beta α) (Cycle.coboundary (ρ := ρ.comp H.subtype) hn ha hα hr.2.1)
  have hw0 (h : H) (hh : δ h = 1) : w h = 0 := by
    rw [he]
    apply Finset.sum_eq_zero
    intro t _
    have ht : δ (transferConj H t h) = 1 := by
      change (δ (transferConj H t h)).toAdd = 0
      exact (hd.2.1 t.out h).trans (by rw [hh, toAdd_one, smul_zero])
    rw [Cycle.f_zero ht, map_zero]
  obtain ⟨z, U, hl, hzc, hzt, hu, hz⟩ := signed_adjust ho hχ hm w hw hc (firstSum H χ α) hwA
  refine ⟨z, U, hl, hzc, hzt, hu, ?_, ?_, ?_⟩
  · intro h hh
    rw [hz, hw0 h hh, zero_sub, neg_sub]
  · intro h hh
    have hh' := hwA h
    change m • w h = (ρ h).toAdd (firstSum H χ α) - firstSum H χ α at hh'
    rw [hw0 h hh, nsmul_zero] at hh'
    simpa only [ρ, signedAction_apply, hχ, Units.val_one, one_smul] using
      sub_eq_zero.mp hh'.symm
  · intro ι hι
    rw [hz, map_sub, map_sub, hi ι hι, sub_self, sub_zero, he, map_sum]
    simp only [derived_term H ρ χ δ hd.2.1 α Y hY s.red (s.F (s.red Y)) hv hn ha htrace,
      Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

#print axioms first_derivative
end PrimeTwists.Descent
