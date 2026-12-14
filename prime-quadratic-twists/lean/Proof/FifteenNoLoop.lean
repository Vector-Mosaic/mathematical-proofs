import FifteenPic
import ECCentral
import ECNorm

/-!
# No degree-two self-isogeny at discriminant −15

In characteristic zero the tangent character is faithful. Every
endomorphism therefore commutes with the CM action, so belongs to
its image. A degree-two map would give a principal ideal of norm two.
-/

namespace PrimeTwists.Congruent
open Canonical Elliptic TauCeti Isogeny
open scoped NumberField

private theorem tangent_faithful {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Injective (tangent W) := by
  intro f g h
  apply sub_eq_zero.mp
  rcases (f - g).eq_zero_or_exists_ofIsogeny with hfg | ⟨ψ,hψ⟩
  · exact hfg
  have hd := tangent_spec W (Hom.ofIsogeny ψ)
  rw [Hom.pullbackDifferential_ofIsogeny] at hd
  exfalso
  apply ψ.ne_zero_of_pullbackDifferential_eq_smul hd
  rw [← hψ, map_sub, h, sub_self]

theorem no_loop15 (F : Domain) (hd : NumberField.discr F.K = -15)
    {W : WeierstrassCurve ℂ} [W.IsElliptic]
    (a : 𝓞 F.K →+* Endo W) (φ : Isogeny W.toAffine W.toAffine) :
    φ.degree ≠ 2 := by
  intro hφ
  have hc : 0 < F.c := by rw [Domain.c, hd]; decide
  obtain ⟨z, hz⟩ := cm_central hc a (Hom.ofIsogeny φ) (fun y => by
    apply tangent_faithful W
    rw [map_mul, map_mul, mul_comm])
  have hn : Ideal.absNorm (Ideal.span {z}) = 2 := by
    rw [← degree_norm hc a, hz, Hom.degree_ofIsogeny, hφ]
  let I : F.A := ⟨Ideal.span {z}, mem_nonZeroDivisors_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mp (by rw [hn]; decide))⟩
  exact (pic15 F hd I hn).2 ((ClassGroup.mk0_eq_one_iff I.property).mpr ⟨z, rfl⟩)

#print axioms no_loop15

end PrimeTwists.Congruent
