import Mathlib

namespace PrimeTwists.Descent

section Average

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Average the restriction of a cocycle over the image of inertia in a finite
quotient. This needs only the divisibility of the index, even when the coefficient
module has torsion. -/
theorem inertia_average (I H : Subgroup G) [H.Normal] {k : ℕ} (hk : H.index ∣ k)
    (z : G → M) (hc : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hi : ∀ σ ∈ I ⊓ H, z σ = 0) :
    ∃ P : M, ∀ σ ∈ I, k • z σ = σ • P - P := by
  classical
  by_cases hk0 : k = 0
  · exact ⟨0, by simp [hk0]⟩
  let J := H.subgroupOf I
  have hdiv : Nat.card (I ⧸ J) ∣ k := (H.relIndex_dvd_index_of_normal I).trans hk
  have : Finite (I ⧸ J) := (Nat.card_pos_iff.mp
    (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hk0))).2
  let _ := Fintype.ofFinite (I ⧸ J)
  let a : I ⧸ J → M := Quotient.lift (fun x : I => z x) (by
    intro x y hxy
    have h : x⁻¹ * y ∈ J := QuotientGroup.leftRel_apply.mp hxy
    have hz := hi (x⁻¹ * y : I) ⟨(x⁻¹ * y).property, h⟩
    change z ((x : G)⁻¹ * y) = 0 at hz
    change z (x : G) = z (y : G)
    rw [← mul_inv_cancel_left (x : G) (y : G), hc, hz, smul_zero, add_zero])
  let S := ∑ t : I ⧸ J, a t
  rw [Nat.card_eq_fintype_card] at hdiv
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨m • (-S), fun σ hσ => ?_⟩
  let u : I ⧸ J := QuotientGroup.mk (⟨σ, hσ⟩ : I)
  have hs : S = Fintype.card (I ⧸ J) • z σ + σ • S := by
    calc
      S = ∑ t : I ⧸ J, a (u * t) :=
        (Fintype.sum_bijective (u * ·) (Group.mulLeft_bijective u) _ a (fun _ => rfl)).symm
      _ = ∑ t : I ⧸ J, (z σ + σ • a t) := by
        apply Finset.sum_congr rfl
        intro t _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
        rw [show u * QuotientGroup.mk x = QuotientGroup.mk ((⟨σ, hσ⟩ : I) * x)
          from (QuotientGroup.mk_mul J _ _).symm]
        exact hc σ x
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                     ← Finset.smul_sum]
  have he : Fintype.card (I ⧸ J) • z σ = σ • (-S) - (-S) := by
    rw [smul_neg, sub_neg_eq_add]
    exact eq_neg_add_iff_add_eq.mpr (by rw [add_comm]; exact hs.symm)
  rw [hm, Nat.mul_comm, mul_smul, he, smul_sub, smul_comm σ m]

/-- A continuous representative vanishing on all of inertia after multiplying by
the given index multiple and subtracting the explicit coboundary. -/
theorem inertia_adjusted [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul G M] (I H : Subgroup G) [H.Normal] {k : ℕ} (hk : H.index ∣ k)
    (z : G → M) (hz : Continuous z) (hc : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hi : ∀ σ ∈ I ⊓ H, z σ = 0) :
    ∃ (P : M) (y : G → M), Continuous y ∧ (∀ σ τ, y (σ * τ) = y σ + σ • y τ) ∧
      (∀ σ ∈ I, y σ = 0) ∧ ∀ σ, k • z σ = y σ + (σ • P - P) := by
  obtain ⟨P, hP⟩ := inertia_average I H hk z hc hi
  refine ⟨P, fun σ => k • z σ - (σ • P - P), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro σ τ
    dsimp only
    rw [hc, smul_add, mul_smul, smul_sub, smul_sub, smul_comm σ k]
    abel
  · exact fun σ hσ => sub_eq_zero.mpr (hP σ hσ)
  · exact fun σ => (sub_add_cancel _ _).symm

#print axioms inertia_adjusted

end Average

end PrimeTwists.Descent
