import ECReductions
import ECCompose
import ECCentral
import ECNorm

/-!
# Freeness of the ideal class action

Composing an ideal inclusion with the inverse of an equivariant
isomorphism gives a CM endomorphism. Its generator divides every
element of the ideal, and its degree gives the ideal's absolute norm.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped NumberField

/-- Right divisibility by a nonzero CM endomorphism implies divisibility in the order. -/
private theorem cm_dvd_of_factor {K : Type} [Field K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] {F : Canonical.Domain}
    (hc : 0 < F.c) (a : 𝓞 F.K →+* Endo W) {α z : 𝓞 F.K}
    (hn : a α ≠ 0) (g : Endo W) (hg : a z = g * a α) : α ∣ z := by
  have hcomm (x y : 𝓞 F.K) : a x * a y = a y * a x := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hcentral (x : 𝓞 F.K) : g * a x = a x * g := by
    apply mul_right_cancel₀ hn
    rw [mul_assoc, hcomm x α, ← mul_assoc, ← hg, mul_assoc, ← hg, hcomm]
  obtain ⟨y, hy⟩ := cm_central hc a g hcentral
  refine ⟨y, cm_injective (F := F) a ?_⟩
  rw [mul_comm α, map_mul, hy, hg]

private theorem principal_of_same_norm {F : Canonical.Domain} (I : F.A) (α : 𝓞 F.K)
    (hle : I.val ≤ Ideal.span {α}) (hn : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I.val) :
    ClassGroup.mk0 I = 1 := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have h := congrArg Ideal.absNorm hJ
  rw [map_mul, hn] at h
  have ht : J = ⊤ := Ideal.absNorm_eq_one_iff.mp
    (Nat.eq_of_mul_eq_mul_left (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (h.symm.trans (mul_one _).symm))
  rw [ht, Ideal.mul_top] at hJ
  exact (ClassGroup.mk0_eq_one_iff I.property).mpr ⟨α, hJ⟩

/-- Isomorphic curves with the specified CM actions have the same ideal class. -/
theorem class_free {K : Type} [Field K] [IsAlgClosed K] {F : Canonical.Domain}
    {ρ : 𝓞 F.K →+* K} (D : Family K F ρ) (hc : 0 < F.c) {i j : F.Pic}
    (e : Isogeny (D.W i).toAffine (D.W j).toAffine) (he : e.degree = 1)
    (hi : Intertwines (F := F) (D.action i) (D.action j) e) : i = j := by
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective (i * j⁻¹)
  have hij : i = ClassGroup.mk0 I * j := by rw [hI, inv_mul_cancel_right]
  obtain ⟨μ,hμ,hact,hfac⟩ := D.inclusion I j i hij
  have hlin := hact.trans (hi.inverse he)
  obtain ⟨α,hα⟩ := cm_central hc (D.action i) (Hom.ofIsogeny (e.dual.comp μ))
    (fun z => (hlin z).symm)
  have hnorm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I.val := by
    rw [← degree_norm hc (D.action i), hα, Hom.degree_ofIsogeny, Isogeny.degree_comp,
      Isogeny.degree_dual, he, one_mul, hμ]
  have hle : I.val ≤ Ideal.span {α} := by
    intro z hz
    by_cases hz0 : z = 0
    · exact hz0.symm ▸ (Ideal.span {α}).zero_mem
    obtain ⟨d,hd⟩ := hfac z hz hz0
    apply Ideal.mem_span_singleton.mpr
    apply cm_dvd_of_factor hc (D.action i) (by rw [hα]; exact Hom.ofIsogeny_ne_zero _)
      ((Hom.ofIsogeny d).comp (Hom.ofIsogeny e))
    rw [hd, hα, Hom.mul_def, ← Hom.ofIsogeny_comp_ofIsogeny,
      ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.dual_ofIsogeny, Hom.comp_assoc,
      ← Hom.comp_assoc (Hom.ofIsogeny e), Hom.comp_dual_self, Hom.degree_ofIsogeny,
      he, one_smul, Hom.id_comp]
  rw [hij, principal_of_same_norm (F := F) I α hle hnorm, one_mul]

#print axioms class_free
end PrimeTwists.Elliptic
