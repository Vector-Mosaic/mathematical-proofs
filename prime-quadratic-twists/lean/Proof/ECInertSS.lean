import ECReductions
import ECLevel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular

/-!
# Supersingularity at an inert prime

A nonzero point killed by the characteristic would generate the entire
geometric p-torsion. Its scalars would give a character of the CM order
into the prime field, making the discriminant a square there.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] [IsAlgClosed K] {W : WeierstrassCurve K} [W.IsElliptic]
    {F : Domain} {p : ℕ}

private theorem ss_iff : W.IsSupersingular p ↔
    ∀ T : W.toAffine.Point, p • T = 0 → T = 0 := by
  rw [W.isSupersingular_iff_of_isAlgClosed K]
  change AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) = ⊥ ↔ _
  simp only [AddSubgroup.eq_bot_iff_forall, AddSubgroup.torsionBy.nsmul_iff]

variable [Fact p.Prime]

theorem prime_ne_char (h : W.IsSupersingular p) (T : W.toAffine.Point) :
    addOrderOf T ≠ p := by
  intro he
  obtain ⟨ht, ht₀⟩ := addOrderOf_eq_prime_iff.mp he
  exact ht₀ (ss_iff.mp h T ht)

theorem inert_ss [CharP K p] (a : 𝓞 F.K →+* Endo W)
    (hΔ : NumberField.discr F.K ≡ 1 [ZMOD 8])
    (hi : legendreSym p (NumberField.discr F.K) = -1) : W.IsSupersingular p := by
  refine ss_iff.mpr fun T ht => ?_
  by_contra ht₀
  have hord : addOrderOf T = p := addOrderOf_eq_prime ht ht₀
  have hcyc := WeierstrassCurve.torsionBy_eq_zmultiples p W ht ht₀
  have hmem : ∀ z, a z ∈ level T := by
    intro z
    have h : (a z).pointMap T ∈ AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul, ht, Hom.pointMap_zero]
    rw [hcyc] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    exact (level_mem T _).mpr ⟨k,hk.symm⟩
  let q := (scalar T hord).comp (a.codRestrict (level T) hmem)
  have hd : 1 - 4 * F.c = NumberField.discr F.K := by
    have := hΔ.eq
    unfold Domain.c
    omega
  have hr := congrArg q F.theta_relation
  rw [hd, map_pow, map_intCast, sq] at hr
  exact (legendreSym.eq_neg_one_iff p).mp hi ⟨_,hr.symm⟩

end PrimeTwists.Elliptic

#print axioms PrimeTwists.Elliptic.inert_ss
#print axioms PrimeTwists.Elliptic.prime_ne_char
