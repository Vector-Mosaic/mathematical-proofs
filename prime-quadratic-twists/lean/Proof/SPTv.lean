import SPTvBase
import SPTvLinear
import SCLBound

/-!
# A dichotomy for the mod-ℓ Galois image of a fixed elliptic curve

The bound on rational cyclic subgroups excludes invariant lines at every large
prime. Cauchy's theorem and the transvection argument then suffice, without a
classification of finite subgroups of the general linear group.
-/

namespace PrimeTwists.ShaProof

open scoped Classical WeierstrassCurve

/-- For all sufficiently large primes the Galois representation moves every line. -/
theorem modAction_moves (E : ShortCurve) :
    ∃ N : ℕ, ∀ ℓ > N, ∀ [Fact ℓ.Prime], ∀ P : modTorsion E ℓ, P ≠ 0 →
      ∃ g : GQ, ∀ c : ZMod ℓ, modAction E ℓ g P ≠ c • P := by
  obtain ⟨K, hK⟩ := stable_bound E
  refine ⟨max K 2, ?_⟩
  intro ℓ hℓ hprime P hP
  have hp : P.val ≠ 0 := fun h => hP (Subtype.ext h)
  have ht : addOrderOf P.val = ℓ^1 := by
    rw [pow_one]
    exact addOrderOf_eq_prime (AddSubgroup.torsionBy.nsmul_iff.mp P.property) hp
  by_contra! hf
  have hst (g : GQ) : Tate.act E.model g P.val ∈ AddSubgroup.zmultiples P.val := by
    obtain ⟨c,hc⟩ := hf g
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul] at hc
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(c.val:ℤ), ?_⟩
    rw [natCast_zsmul, ← AddSubgroup.coe_nsmul, ← hc, modAction_apply]
  have h := hK ℓ 1 hprime.out ((le_max_right _ _).trans_lt hℓ).ne' P.val ht hst
  rw [pow_one] at h
  exact ((le_max_left _ _).trans_lt hℓ).not_ge h

/-- Either the geometric action contains negation, or its order is prime to ℓ. -/
theorem image_dichotomy (E : ShortCurve) :
    ∃ N : ℕ, ∀ ℓ > N, ∀ [Fact ℓ.Prime],
      (∃ σ : GQ, ∀ P : Tate.Points E.model, ℓ • P = 0 → Tate.act E.model σ P = -P) ∨
      ℓ.Coprime (Nat.card (modAction E ℓ).range) := by
  obtain ⟨N,hN⟩ := modAction_moves E
  refine ⟨N, ?_⟩
  intro ℓ hℓ hprime
  by_cases h : ℓ ∣ Nat.card (modAction E ℓ).range
  · left
    obtain ⟨g, hg, hneg⟩ :=
      image_neg_of_dvd (modAction E ℓ).range (modTorsion_card E ℓ)
        (fun P hP => by
          obtain ⟨σ, hσ⟩ := hN ℓ hℓ P hP
          exact ⟨_, ⟨σ, rfl⟩, hσ⟩) h
    obtain ⟨σ, rfl⟩ := hg
    exact ⟨σ, fun P hP => congrArg Subtype.val
      (hneg ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩)⟩
  · exact .inr (hprime.out.coprime_iff_not_dvd.mpr h)

#print axioms image_dichotomy
end PrimeTwists.ShaProof
