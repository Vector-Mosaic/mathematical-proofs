import SBBase
import SPTvBase
import KDInertiaAverage

/-!
# Control of restriction to the kernel of the torsion action

A cocycle vanishing on that kernel factors through the action. A central
element therefore acts trivially on its class. Alternatively, averaging
annihilates the class by the order of the image. Both arguments keep
the correcting point in the original torsion group.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {m C : ℕ}

/-- Sah's identity in a form allowing a multiple of the central difference. -/
theorem control_center (σ : GQ) (c : ℤ)
    (hcomm : ∀ (g : GQ) (P : Tate.Points E.model), m • P = 0 →
      Tate.act E.model σ (Tate.act E.model g P) =
      Tate.act E.model g (Tate.act E.model σ P))
    (hs : ∀ P : Tate.Points E.model, m • P = 0 →
      c • (Tate.act E.model σ P - P) = C • P) : Control E m C := by
  intro z hz hk
  have h (g t : GQ) : z (g*t) = z g + Tate.act E.model g (z t) := by
    simpa using hz.cocycle g t
  refine ⟨c • z σ, by rw [smul_comm, hz.torsion, zsmul_zero], fun g => ?_⟩
  have hq : Quiet E m ((g*σ)⁻¹ * (σ*g)) := by
    intro P hP
    apply (Tate.act E.model (g*σ)).injective
    rw [← Tate.act_mul, mul_inv_cancel_left, Tate.act_mul, Tate.act_mul, hcomm g P hP]
  have he := h (g*σ) ((g*σ)⁻¹ * (σ*g))
  rw [mul_inv_cancel_left, hk _ hq, map_zero, add_zero, h, h] at he
  have hi : Tate.act E.model σ (z g) - z g = Tate.act E.model g (z σ) - z σ := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm, he, add_comm]
  rw [← hs _ (hz.torsion g), hi, zsmul_sub, map_zsmul]

private theorem torsion_congr {M : Type*} [AddCommGroup M] {P : M} (hP : m • P = 0)
    {a b : ℕ} (h : (a : ZMod m) = (b : ZMod m)) : a • P = b • P :=
  nsmul_eq_nsmul_iff_modEq.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hP))

/-- Turn a scalar modulo the division level into a control bound. -/
theorem control_scalar (σ : GQ) (u c : ℕ)
    (hu : ∀ P : Tate.Points E.model, m • P = 0 → Tate.act E.model σ P = u • P)
    (hc : (c : ZMod m) * ((u : ZMod m) - 1) = (C : ZMod m)) :
    Control E m C := by
  apply control_center σ (c : ℤ)
  · intro g P hP
    rw [hu _ (by rw [← map_nsmul, hP, map_zero]), hu P hP, map_nsmul]
  · intro P hP
    rw [hu P hP, natCast_zsmul, nsmul_sub, ← mul_smul, sub_eq_iff_eq_add, ← add_nsmul]
    apply torsion_congr hP
    rw [Nat.cast_mul, Nat.cast_add, ← hc, mul_sub, mul_one, sub_add_cancel]

/-- Remove a coprime control factor, using the inverse on the same torsion. -/
theorem Control.of_coprime [NeZero m] (hc : Control E m C) (hm : m.Coprime C) : Control E m 1 := by
  intro z hz hk
  obtain ⟨X, hX, h⟩ := hc z hz hk
  let u := ZMod.unitOfCoprime C hm.symm
  let d := (↑(u⁻¹) : ZMod m).val
  have hd : ((d * C : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, Nat.cast_one, show (d : ZMod m) = ↑(u⁻¹) from ZMod.natCast_zmod_val _,
      ← ZMod.coe_unitOfCoprime C hm.symm]
    exact Units.inv_mul u
  refine ⟨d • X, by rw [smul_comm, hX, nsmul_zero], fun g => ?_⟩
  rw [← torsion_congr (hz.torsion g) hd, mul_smul, h, nsmul_sub, map_nsmul]

theorem control_neg {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (σ : GQ) (hs : ∀ P : Tate.Points E.model, ℓ • P = 0 → Tate.act E.model σ P = -P) :
    Control E ℓ 1 := by
  have hp : ℓ.Prime := Fact.out
  suffices h : Control E ℓ 2 from h.of_coprime
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hℓ))
  apply control_center σ (-1)
  · intro g P hP
    rw [hs _ (by rw [← map_nsmul, hP, map_zero]), hs P hP, map_neg]
  · intro P hP
    rw [hs P hP, neg_one_smul, neg_sub, sub_neg_eq_add, two_smul]

theorem control_average (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime] :
    Control E ℓ (Nat.card (modAction E ℓ).range) := by
  intro z hz hk
  let ρ := modAction E ℓ
  let _ : DistribMulAction GQ (modTorsion E ℓ) := DistribMulAction.compHom _ ρ
  let a (g : GQ) : modTorsion E ℓ :=
    ⟨z g, AddSubgroup.torsionBy.nsmul_iff.mpr (hz.torsion g)⟩
  have ha (g t : GQ) : a (g*t) = a g + g • a t := by
    apply Subtype.ext
    change z (g*t) = z g + Tate.act E.model g (z t)
    simpa using hz.cocycle g t
  have hker (g : GQ) (hg : g ∈ (⊤ : Subgroup GQ) ⊓ ρ.ker) : a g = 0 := by
    apply Subtype.ext
    apply hk
    intro P hP
    let X : modTorsion E ℓ := ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩
    change (ρ g X).val = X.val
    rw [show ρ g = 1 from hg.2]
    rfl
  obtain ⟨X,hX⟩ := inertia_average ⊤ ρ.ker (dvd_of_eq (Subgroup.index_ker ρ)) a ha hker
  exact ⟨X.val, AddSubgroup.torsionBy.nsmul_iff.mp X.property,
    fun g => congrArg Subtype.val (hX g trivial)⟩

#print axioms control_scalar
#print axioms control_neg
#print axioms control_average
#print axioms Control.of_coprime

end PrimeTwists.ShaProof
