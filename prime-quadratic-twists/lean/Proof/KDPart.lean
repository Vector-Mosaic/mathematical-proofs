import KDRows
import KDTwistTrace
import KDFibre
import ProjectEigen

open scoped Classical WeierstrassCurve

namespace PrimeTwists.Descent

open Varying

variable {B : ShortCurve} {D d : ℤ}

/-- The selected component on the fixed twist transforms by the imaginary
quadratic character. -/
theorem part_twist_eigen (Y : ClassPoint B D d) (h : D * d < 0) (hd : (D : ℚ) ≠ 0)
    (g : GQ) :
    Tate.act (B.twist D hd).model g ((Tate.twistEquiv B hd Y.qD).symm (part Y)) =
      ((Y.qD.mul Y.qd).χ g : ℤ) • (Tate.twistEquiv B hd Y.qD).symm (part Y) := by
  apply (Tate.twistEquiv B hd Y.qD).injective
  rw [Tate.twistEquiv_act, map_zsmul, AddEquiv.apply_symm_apply, part_eigen Y h,
    QuadraticAction.mul_χ, MonoidHom.mul_apply, Units.val_mul, mul_smul]

section Projection

variable {p : ℕ} [Fact p.Prime] {s : Fibre B p} {H : Subgroup GQ}
  {δ : H →* Multiplicative (ZMod (p+1))} {χ : GQ →* ℤˣ}

private theorem rotation_restrict [H.Normal] (hrot : Rotation H χ p δ)
    {J : Subgroup GQ} [J.Normal] (hJ : J ≤ H) :
    Rotation J χ p (δ.comp (Subgroup.inclusion hJ)) := by
  obtain ⟨hc, hconj, hinr, hodd⟩ := hrot
  exact ⟨hc.comp_continuous (Subgroup.continuous_inclusion hJ),
    fun t u => hconj t (Subgroup.inclusion hJ u),
    fun r _ hr u => hinr r hr (Subgroup.inclusion hJ u),
    fun u => hodd (Subgroup.inclusion hJ u)⟩

private theorem row_restrict {X : Tate.Points B.model} (hr : Row s δ X)
    {J : Subgroup GQ} (hJ : J ≤ H) :
    Row s (δ.comp (Subgroup.inclusion hJ)) X := by
  obtain ⟨β, hβ, hs, hred⟩ := hr
  exact ⟨β, fun u => hβ (Subgroup.inclusion hJ u), hs, hred⟩

/-- Complex conjugation reverses the cyclic indexing. Pairing i with −i
makes the projected family rotate in the original direction. -/
private theorem projected_row [H.Normal] (Y : ClassPoint B D d) (h : D * d < 0)
    (hrot : Rotation H (Y.qD.mul Y.qd).χ p δ) (hr : Row s δ Y.point) :
    Row s δ (part Y) := by
  obtain ⟨β, hβ, hs, hred⟩ := hr
  let ε : ℤ := Y.qD.χ cc
  refine ⟨fun i => β i - ε • Tate.act B.model cc (β (-i)), ?_, ?_, ?_⟩
  · intro u i
    let v : H := ⟨cc⁻¹ * u * cc, (inferInstance : H.Normal).conj_mem' _ u.property _⟩
    have hv : (δ v).toAdd = -(δ u).toAdd := by
      have hc : (Y.qD.mul Y.qd).χ cc = -1 :=
        Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
      simpa only [hc, Units.val_neg, Units.val_one, neg_one_smul] using hrot.2.1 cc u
    have huv : (u : GQ) * cc = cc * (v : GQ) := by
      change _ = cc * (cc⁻¹ * (u : GQ) * cc)
      rw [← mul_assoc, mul_inv_cancel_left]
    dsimp only
    rw [map_sub, hβ, map_zsmul, ← Tate.act_mul, huv, Tate.act_mul, hβ, hv, neg_add]
  · have hneg : (∑ i, β (-i)) = ∑ i, β i :=
      Fintype.sum_equiv (Equiv.neg _) _ β fun _ => rfl
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, hneg, hs,
      map_zsmul, part, zsmul_sub, smul_comm ε (fibreTrace s)]
  · intro g i
    dsimp only
    rw [map_sub, map_zsmul, ← Tate.act_mul, map_sub, map_zsmul, hred, hred, part,
      map_sub, map_zsmul, ← Tate.act_mul, map_sub, map_zsmul, map_sub, map_zsmul]

end Projection

/-- Twisting the projected row requires one factor of the twisting character at
Frobenius, both for its sum and for its specialization. The kernel equivalence
suffices to compare reductions. -/
private theorem twist_layer (hd : (D : ℚ) ≠ 0) (q : QuadraticAction D)
    {p : ℕ} [Fact p.Prime] {s : Fibre B p} {s' : Fibre (B.twist D hd) p}
    (hk : ∀ X, s.red (Tate.twistEquiv B hd q X) = 0 ↔ s'.red X = 0)
    {χ : GQ →* ℤˣ} {H : Subgroup GQ} [H.Normal]
    (hH : ∀ u : H, q.χ u = 1) {δ : H →* Multiplicative (ZMod (p+1))}
    (hrot : Rotation H χ p δ) {T : Tate.Points (B.twist D hd).model}
    (heigen : ∀ g : GQ, Tate.act _ g T = (χ g : ℤ) • T)
    (hr : Row s δ (Tate.twistEquiv B hd q T)) :
    Layer (B.twist D hd) T χ H p s' := by
  obtain ⟨β, hβ, hs, hred⟩ := hr
  let e := Tate.twistEquiv B hd q
  let η : ℤ := q.χ (frob p)
  refine ⟨δ, hrot, fun i => e.symm (η • β i), ?_, ?_, ?_⟩
  · intro u i
    apply e.injective
    dsimp only [e]
    rw [Tate.twistEquiv_act, hH, Units.val_one, one_zsmul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, map_zsmul, hβ]
  · apply e.injective
    rw [map_sum, map_zsmul, fibre_trace_twist B hd q s s', mul_smul]
    simp only [e, AddEquiv.apply_symm_apply, ← Finset.smul_sum, hs, η]
  · intro g i
    have hT : (q.χ g : ℤ) • Tate.act B.model g (e T) = (χ g : ℤ) • e T := by
      unfold e
      rw [← Tate.twistEquiv_act, heigen, map_zsmul]
    dsimp only
    rw [s'.equivariant, ← map_zsmul, ← sub_eq_zero, ← map_sub, ← hk, map_sub, map_sub,
      sub_eq_zero]
    calc
      _ = η • s.F (s.red ((q.χ g : ℤ) • Tate.act B.model g (e T))) := by
        unfold e
        rw [Tate.twistEquiv_act, AddEquiv.apply_symm_apply, map_zsmul, map_zsmul, map_zsmul,
          hred, map_zsmul, map_zsmul, smul_comm (q.χ g : ℤ) η]
      _ = _ := by
        rw [hT, map_zsmul, map_zsmul, smul_comm η (χ g : ℤ), s.equivariant,
          map_zsmul, map_zsmul, Tate.twistEquiv_act, map_zsmul]

/-- Project rows to the first layers on the fixed twist. The only change in the
open normal subgroup is to intersect it with the kernel of the twisting sign. -/
theorem part_layers (Y : ClassPoint B D d) (h : D * d < 0) (hd : (D : ℚ) ≠ 0)
    (hr : Rows B Y.point (Y.qD.mul Y.qd).χ) :
    FirstLayers (B.twist D hd) ((Tate.twistEquiv B hd Y.qD).symm (part Y)) (Y.qD.mul Y.qd).χ := by
  obtain ⟨H, hnormal, hopen, hχ, N, hN⟩ := hr
  let J := H ⊓ Y.qD.χ.ker
  have hJ : J ≤ H := inf_le_left
  have hker : IsOpen (Y.qD.χ.ker : Set GQ) :=
    Y.qD.continuous.isOpen_preimage {1} (isOpen_discrete _)
  obtain ⟨M, hM⟩ := twist_fibres_inr_away B D hd Y.qD
  refine ⟨J, inferInstance, hopen.inter hker, fun u => hχ (Subgroup.inclusion hJ u),
    max N M, ?_⟩
  intro p hp _ hi
  obtain ⟨hpN, hpM⟩ := max_lt_iff.mp hp
  obtain ⟨s, s', hinr, hk⟩ := hM p hpM
  obtain ⟨δ, hrot, hrow⟩ := hN p hpN hi s
  refine ⟨s', hinr, twist_layer hd Y.qD hk (fun u : J => u.property.2)
    (rotation_restrict hrot hJ) (part_twist_eigen Y h hd) ?_⟩
  rw [AddEquiv.apply_symm_apply]
  exact row_restrict (projected_row Y h hrot hrow) hJ

#print axioms part_twist_eigen
#print axioms part_layers

end PrimeTwists.Descent
