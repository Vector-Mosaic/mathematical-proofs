import ECReductions

/-!
# Two distinct degree-two kernels in a CM family

The two roots of the generator polynomial modulo two give two ideals
of norm two. The inclusion maps have kernels on which the generator
acts respectively by zero and by the identity.
-/

namespace PrimeTwists.Elliptic.Specialize
open Canonical Orientations TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {F : Canonical.Domain} {n : ℕ}

private theorem ideal_two (hs : SplitField n F) (t : ℤ) (ht : t = 0 ∨ t = 1) :
    ∃ I : F.A, Ideal.absNorm I.val = 2 ∧ F.theta - t ∈ I.val := by
  have hc : (F.c : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hs.2.1
    refine ⟨a, ?_⟩
    rw [Domain.c, ha]
    omega
  have hm : (t : ZMod 2) * t = (-F.c) • (1 : ZMod 2) + (1 : ℤ) • (t : ZMod 2) := by
    rcases ht with rfl | rfl <;> simp [zsmul_eq_mul, hc]
  let f : CMOrder F.c →ₐ[ℤ] ZMod 2 := QuadraticAlgebra.lift ⟨t, hm⟩
  let q := f.comp F.order.toAlgHom
  have hθ : q F.theta = t := by
    simp [q, Domain.theta, f, QuadraticAlgebra.lift_apply_apply]
  have hq : Function.Surjective q := by
    intro x
    exact ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let J := RingHom.ker q.toRingHom
  have hn : Ideal.absNorm J = 2 := by
    have e : (𝓞 F.K ⧸ J) ≃ₐ[ℤ] ZMod 2 := Ideal.quotientKerAlgEquivOfSurjective hq
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨⟨J, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)⟩, hn, ?_⟩
  change q (F.theta - t) = 0
  rw [map_sub, map_intCast, hθ, sub_self]

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {ρ : 𝓞 F.K →+* K}

private theorem neighbor (D : Family K F ρ) (i : F.Pic) (I : F.A)
    (hn : Ideal.absNorm I.val = 2) :
    ∃ (j : F.Pic) (φ : Isogeny (D.W i).toAffine (D.W j).toAffine)
      (P : (D.W i).toAffine.Point), φ.degree = 2 ∧ P ≠ 0 ∧ (2 : ℕ) • P = 0 ∧
      φ.toPointHom P = 0 ∧ ∀ z ∈ I.val, (D.action i z).pointMap P = 0 := by
  let j := (ClassGroup.mk0 I)⁻¹ * i
  obtain ⟨φ,hd,-,hfac⟩ := D.inclusion I j i (by simp [j])
  have hdeg := hd.trans hn
  have hcard : 2 ∣ Nat.card φ.toPointHom.ker := by
    rw [φ.card_ker_toPointHom_eq_degree, hdeg]
  obtain ⟨T,hT⟩ := exists_prime_addOrderOf_dvd_card' 2 hcard
  have ht : addOrderOf T.val = 2 :=
    (addOrderOf_injective φ.toPointHom.ker.subtype Subtype.val_injective T).trans hT
  refine ⟨j, φ, T.val, hdeg, ?_, ht ▸ addOrderOf_nsmul_eq_zero T.val, T.property, ?_⟩
  · intro h
    rw [h, addOrderOf_zero] at ht
    contradiction
  intro z hz
  by_cases h : z = 0
  · rw [h, map_zero, Hom.zero_pointMap]
  obtain ⟨d,he⟩ := hfac z hz h
  rw [he, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    Hom.pointMap_ofIsogeny_eq_toPointHom φ, show φ.toPointHom T.val = 0 from T.property,
    Hom.pointMap_zero]

/-- The two outgoing ideal isogenies have different nonzero points of order two in their kernels. -/
theorem two_neighbors (D : Family K F ρ) (hs : SplitField n F) (i : F.Pic) :
    ∃ (j k : F.Pic) (φ : Isogeny (D.W i).toAffine (D.W j).toAffine)
      (ψ : Isogeny (D.W i).toAffine (D.W k).toAffine) (P Q : (D.W i).toAffine.Point),
      φ.degree = 2 ∧ ψ.degree = 2 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧
      (2 : ℕ) • P = 0 ∧ (2 : ℕ) • Q = 0 ∧ φ.toPointHom P = 0 ∧ ψ.toPointHom Q = 0 := by
  obtain ⟨I,hI,h0⟩ := ideal_two hs 0 (Or.inl rfl)
  obtain ⟨J,hJ,h1⟩ := ideal_two hs 1 (Or.inr rfl)
  obtain ⟨j,φ,P,hφ,hP,h2P,hφP,hθP⟩ := neighbor D i I hI
  obtain ⟨k,ψ,Q,hψ,hQ,h2Q,hψQ,hθQ⟩ := neighbor D i J hJ
  refine ⟨j,k,φ,ψ,P,Q,hφ,hψ,hP,hQ,?_,h2P,h2Q,hφP,hψQ⟩
  intro he
  subst Q
  rw [Int.cast_zero, sub_zero] at h0
  rw [Int.cast_one] at h1
  have h := hθQ _ h1
  rw [map_sub, map_one, Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap,
    hθP _ h0, zero_sub, neg_eq_zero] at h
  exact hP h

#print axioms two_neighbors
end PrimeTwists.Elliptic.Specialize
