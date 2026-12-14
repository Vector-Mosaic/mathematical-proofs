import KDReal
import KDOrbit

/-!
# Transport to and from the principal CM curve

Complex conjugation changes the embedding of the imaginary quadratic
field while preserving the principal invariant. This allows the orbit
over the quadratic field to supply isogenies from all conjugates.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve

variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

/-- The inclusion from the ideal of class i to the unit ideal. -/
theorem family_to_principal (D : Family Tate.K F (cmType τ)) (i : F.Pic) :
    Nonempty (Isogeny (D.W i).toAffine (D.W 1).toAffine) := by
  obtain ⟨I, _, hI⟩ := choose_ideals F.K 1 one_ne_zero
  obtain ⟨e, _⟩ := D.inclusion (I i) 1 i (by rw [(hI i).1, mul_one])
  exact ⟨e⟩

/-- A fixed isogeny is available from the principal curve to each member. -/
theorem family_from_principal (D : Family Tate.K F (cmType τ)) (i : F.Pic) :
    Nonempty (Isogeny (D.W 1).toAffine (D.W i).toAffine) := by
  obtain ⟨e⟩ := family_to_principal D i
  exact ⟨e.dual⟩

private theorem fixes_of_root (τ : F.K →ₐ[ℚ] Tate.K) (g : GQ)
    (h : g (cmType τ (2 * F.theta - 1)) = cmType τ (2 * F.theta - 1)) :
    ∀ z : F.K, g (τ z) = τ z := by
  have ht : g.toRingHom.comp (cmType τ) = cmType τ := by
    apply theta_ext F
    change g (cmType τ F.theta) = cmType τ F.theta
    rw [map_sub, map_one, map_mul, map_ofNat, map_sub, map_one, map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num : (2 : Tate.K) ≠ 0) (sub_left_inj.mp h)
  have he : g.toRingHom.comp τ.toRingHom = τ.toRingHom :=
    IsFractionRing.ringHom_ext (A := 𝓞 F.K) (fun x => DFunLike.congr_fun ht x)
  exact fun z => DFunLike.congr_fun he z

theorem fixes_cm_or_conjugate (τ : F.K →ₐ[ℚ] Tate.K) (hs : SplitField n F) (g : GQ) :
    (∀ z : F.K, g (τ z) = τ z) ∨
      ∀ z : F.K, (g * Tate.conjugation Tate.embedding) (τ z) = τ z := by
  let c := Tate.conjugation Tate.embedding
  have hd : 1 - 4 * F.c = NumberField.discr F.K := by
    have := hs.2.1.eq
    unfold Domain.c
    omega
  have he := congrArg (cmType τ) F.theta_relation
  rw [hd, map_pow, map_intCast] at he
  obtain ⟨q,hq⟩ := QuadraticAction.exists_of_root (NumberField.discr_ne_zero F.K) _ he
  have hc : q.χ c = -1 := by
    apply Units.ext
    exact (q.at_conj_of_apply (Tate.conjugation_apply Tate.embedding)).trans
      (Int.sign_eq_neg_one_of_neg (lt_trans hs.1 (by decide)))
  rcases Int.units_eq_one_or (q.χ g) with h|h
  · left
    apply fixes_of_root
    rw [← hq]
    exact (q.fix_iff _).mpr h
  · right
    apply fixes_of_root
    rw [← hq]
    exact (q.fix_iff _).mpr (by rw [map_mul,h,hc]; simp)

/-- Every Galois conjugate of the principal CM curve admits an isogeny back to it. -/
theorem family_conjugate_to_principal (D : Family Tate.K F (cmType τ))
    (hs : SplitField n F)
    (hreal : Tate.conjugation Tate.embedding (D.W 1).j = (D.W 1).j)
    (g : GQ) :
    Nonempty (Isogeny ((D.W 1).map g.toRingHom).toAffine (D.W 1).toAffine) := by
  obtain ⟨i, hi⟩ : ∃ i : F.Pic, g (D.W 1).j = (D.W i).j := by
    rcases fixes_cm_or_conjugate τ hs g with h | h
    · exact family_j_orbit D hs g h 1
    · obtain ⟨i, hi⟩ := family_j_orbit D hs _ h 1
      rw [AlgEquiv.mul_apply, hreal] at hi
      exact ⟨i, hi⟩
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq ((D.W 1).map g.toRingHom)
    (D.W i) (by rw [map_j]; exact hi)
  obtain ⟨e⟩ := family_to_principal D i
  exact ⟨e.comp (variableChangeIsogeny C hC)⟩

#print axioms family_from_principal
#print axioms family_conjugate_to_principal
end PrimeTwists.Descent
