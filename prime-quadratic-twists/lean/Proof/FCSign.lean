import FCBase
import QRGenus

/-!
# Reflection and the rank of each factor

Conjugation inverts ideal classes and translates by the level ideal.
Inversion preserves the quadratic weights. A fixed translation of the
target points disappears, and the level ideal contributes its genus sign.
Projection then combines this sign with the sign of the discriminant.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open Canonical Varying Elliptic.Specialize TauCeti
open scoped Classical NumberField WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ} {P : Parameter B (conductor B)} {s : ℤˣ}

private theorem level_character (S : Sheet B D d) :
    ∃ I : S.F.A, I.val = RingHom.ker S.quotient.toRingHom ∧
      Ideal.absNorm I.val = conductor B ∧
      (S.genus (ClassGroup.mk0 I) : ℤ) = kroneckerSym D (conductor B) := by
  let J := RingHom.ker S.quotient.toRingHom
  have hn : Ideal.absNorm J = conductor B := by
    let e : (𝓞 S.F.K ⧸ J) ≃ₐ[ℤ] ZMod (conductor B) :=
      Ideal.quotientKerAlgEquivOfSurjective S.onto
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  let I : S.F.A := ⟨J, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    (hn.trans_ne (conductor_ne B))⟩
  have hI : Ideal.absNorm I.val = conductor B := hn
  have hc := (Rankin.coprime S.h (conductor_ne B)).1.symm
  refine ⟨I,rfl,hI,?_⟩
  rw [S.genus_apply I (by rwa [hI]), hI]

private theorem weighted_reflection {J A : Type*} [Group J] [Fintype J] [AddCommGroup A]
    (χ : J →* ℤˣ) (hχ : χ ≠ 1) (j : J) (a : ℤ) (f : J → A) (R : A) :
    (∑ i, (χ i : ℤ) • (a • f (j * i⁻¹) + R)) =
      (a * (χ j : ℤ)) • ∑ i, (χ i : ℤ) • f i := by
  have hx : ∃ x, χ x = -1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun i => (Int.units_eq_one_or _).resolve_right (h i))
  obtain ⟨x,hx⟩ := hx
  have hz : (∑ i, (χ i : ℤ)) = 0 := by
    have h := Equiv.sum_comp (Equiv.mulLeft x) (fun i => (χ i : ℤ))
    simp only [Equiv.coe_mulLeft, map_mul, hx, Units.val_neg, neg_one_mul,
      Finset.sum_neg_distrib] at h
    omega
  simp only [zsmul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hz, zero_smul, add_zero]
  rw [mul_smul, ← Tate.genus_translate, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.inv J) _ _ fun i => ?_
  change (χ i : ℤ) • a • f (j * i⁻¹) = a • (χ i⁻¹ : ℤ) • f (j * i⁻¹)
  rw [map_inv, smul_comm (χ i : ℤ) a]
  rcases Int.units_eq_one_or (χ i) with h | h <;> simp [h]

/-- Conjugation acts on the full genus sum through the Fricke sign and
the genus character of the level ideal. -/
theorem Reflected.conjugation (h : Reflected P s) (S : Sheet B D d) :
    Tate.act B.model cc (S.value P.system) =
      (-(s : ℤ) * kroneckerSym D (conductor B)) • S.value P.system := by
  obtain ⟨I,hI,hn,hg⟩ := level_character S
  obtain ⟨R,hR⟩ := h
  have hχ := genus_nontrivial S (artin_at P.specialize.cm.split)
  apply embed_injective B
  rw [Sheet.value, map_sum, map_sum, map_zsmul, map_sum, ← hg]
  simp_rw [map_zsmul, hR S I hI hn]
  exact weighted_reflection S.genus hχ (ClassGroup.mk0 I) (-(s : ℤ))
    (fun i => embed B (S.points P.system i)) R

private theorem negative_level (S : Sheet B D d) :
    kroneckerSym D (-(conductor B : ℤ)) = D.sign * kroneckerSym D (conductor B) := by
  rw [neg_eq_neg_one_mul, kroneckerSym_mul_right D (by decide : (-1 : ℤ) ≠ 0)
    (Int.natCast_ne_zero.mpr (conductor_ne B)), kroneckerSym_neg_one_right]
  rcases lt_or_gt_of_ne S.h.fixed.ne_zero with h | h
  · rw [ite_eq_left h, Int.sign_eq_neg_one_of_neg h]
  · rw [ite_eq_right h.not_gt, Int.sign_eq_one_of_pos h]

/-- The factor D contributes its own sign in the projection. -/
theorem Reflected.project (h : Reflected P s) (S : Sheet B D d) :
    S.project P.system =
      (1 + (s : ℤ) * kroneckerSym D (-(conductor B : ℤ))) • S.value P.system := by
  rw [Sheet.project, h.conjugation S, ← mul_smul, negative_level S]
  module

private theorem infinite_multiple {A : Type*} [AddCommGroup A] {Y : A}
    (hy : addOrderOf Y = 0) {k : ℤ} (hk : k ≠ 0) : addOrderOf (k • Y) = 0 := by
  have h := addOrderOf_nsmul_eq_zero (k • Y)
  rw [← natCast_zsmul, ← mul_smul] at h
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h
  rw [hy, Nat.cast_zero, zero_dvd_iff] at hd
  exact Int.natCast_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hk)

/-- The projection to the d-twist is zero for the negative D-sign.
Otherwise it is a nonzero multiple of the infinite-order class sum. -/
theorem Reflected.ranks (h : Reflected P s) (S : Sheet B D d)
    (hy : addOrderOf (S.value P.system) = 0) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
    ((B.twist D hD).rank = 1 ↔ (s : ℤ) * kroneckerSym D (-(conductor B : ℤ)) = -1) := by
  have hx : Parametrizes B P P.system := fun _ _ _ _ => by rw [P.system_eq]
  let a := artin_at P.specialize.cm.split
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize P.system S R
  let Y := Z.toClass a
  have he : S.value P.system = Y.point := (S.value_eq R P.system).trans Z.h
  have hY : addOrderOf Y.point = 0 := he ▸ hy
  have hr := sum_eq_one (rank_bound (Descent.genus_bound P hx)) S.h Y
    ⟨S,R,Z,a,rfl⟩ hY hD hd
  have hneg : D * d < 0 := S.h.imag.trans (by decide)
  have hp : part Y = (1 + (s : ℤ) * kroneckerSym D (-(conductor B : ℤ))) • S.value P.system :=
    (projection_eq S R Z a).trans (h.project S)
  refine ⟨hr,?_⟩
  by_cases hs : (s : ℤ) * kroneckerSym D (-(conductor B : ℤ)) = -1
  · rw [hs, add_neg_cancel, zero_zsmul] at hp
    have hm := (either_part Y hneg hY).resolve_left (by rw [hp, addOrderOf_zero]; decide)
    have hpos := rank_of_part (mirror Y) hD (part_eigen _ (by rwa [mul_comm])) hm
    exact iff_of_true (le_antisymm (le_self_add.trans hr.le)
      (Cardinal.one_le_iff_pos.mpr hpos)) hs
  · have hi : addOrderOf (part Y) = 0 := by
      rw [hp]
      exact infinite_multiple hy (by omega)
    have hpos := rank_of_part Y hd (part_eigen _ hneg) hi
    rcases alternatives hr with ⟨h0,_⟩ | ⟨_,h0⟩
    · exact iff_of_false (h0.trans_ne zero_ne_one) hs
    · exact False.elim (hpos.ne' h0)

private theorem value_system {X : Images} (hx : Parametrizes B P X) (S : Sheet B D d) :
    S.value X = S.value P.system := by
  have hs : SplitField (conductor B) S.F := by
    unfold SplitField
    rw [S.disc]
    exact ⟨S.h.imag,S.h.split⟩
  unfold Sheet.value Sheet.points
  rw [P.system_eq]
  simp_rw [hx _ hs]

theorem Reflected.conjugation_of_parametrizes (h : Reflected P s) {X : Images}
    (hx : Parametrizes B P X) (S : Sheet B D d) :
    Tate.act B.model cc (S.value X) = (-(s : ℤ) * kroneckerSym D (conductor B)) • S.value X := by
  rw [value_system hx S]
  exact h.conjugation S

theorem Reflected.ranks_of_parametrizes (h : Reflected P s) {X : Images}
    (hx : Parametrizes B P X) (S : Sheet B D d)
    (hy : addOrderOf (S.value X) = 0) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
    ((B.twist D hD).rank = 1 ↔ (s : ℤ) * kroneckerSym D (-(conductor B : ℤ)) = -1) := by
  rw [value_system hx S] at hy
  exact h.ranks S hy hD hd

#print axioms Reflected.conjugation
#print axioms Reflected.project
#print axioms Reflected.ranks
#print axioms Reflected.conjugation_of_parametrizes
#print axioms Reflected.ranks_of_parametrizes
end PrimeTwists.ModularMap
