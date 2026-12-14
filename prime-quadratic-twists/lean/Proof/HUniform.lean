import HUBase

/-!
# A uniform polynomial relation from relations along every sequence

The polynomials with nonzero constant coefficient in the second variable
are countable and closed under finite products. If none vanishes on the
whole set, choose the i-th pair to avoid the first i polynomials at once.
The complex realization of this sequence then avoids every such polynomial.
-/

noncomputable section

namespace PrimeTwists.Hecke

open Filter Polynomial

private theorem map_relation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : Polynomial (Polynomial ℤ)) (x z : R) :
    f (F.eval₂ (aeval x).toRingHom z) = F.eval₂ (aeval (f x)).toRingHom (f z) := by
  have h : f.comp (aeval (R := ℤ) x).toRingHom = (aeval (R := ℤ) (f x)).toRingHom := by
    apply RingHom.ext
    intro P
    change f ((aeval x) P) = (aeval (f x)) P
    rw [aeval_def, hom_eval₂, aeval_def, RingHom.ext_int (f.comp (algebraMap ℤ R))
      (algebraMap ℤ S)]
  rw [hom_eval₂, h]

/-- Bivariate relations with integral coefficients hold on the chosen ultrafilter
exactly when they hold after realization. -/
theorem Eval.relation_iff (L : Eval) (F : Polynomial (Polynomial ℤ)) (x z : ℕ → Tate.K) :
    F.eval₂ (aeval (L.e x)).toRingHom (L.e z) = 0 ↔
      ∀ᶠ i in Ω, F.eval₂ (aeval (x i)).toRingHom (z i) = 0 := by
  rw [← map_relation, L.vanishes]
  have h (i : ℕ) : (F.eval₂ (aeval x).toRingHom z) i =
      F.eval₂ (aeval (x i)).toRingHom (z i) :=
    map_relation (Pi.evalRingHom (fun _ : ℕ ↦ Tate.K) i) F x z
  exact eventually_congr (Eventually.of_forall fun i ↦
    iff_of_eq (congrArg (fun a : Tate.K ↦ a = 0) (h i)))

/-- A single polynomial suffices for all pairs in X, with the same nonvanishing
condition on its constant coefficient in the second variable. -/
theorem uniform_relation (L : Eval) (X : Set (Tate.K × Tate.K))
    (h : ∀ x z : ℕ → Tate.K, (∀ i, (x i, z i) ∈ X) →
      ∃ F : Polynomial (Polynomial ℤ), F.coeff 0 ≠ 0 ∧
        F.eval₂ (aeval (L.e x)).toRingHom (L.e z) = 0) :
    ∃ F : Polynomial (Polynomial ℤ), F.coeff 0 ≠ 0 ∧
      ∀ x z, (x,z) ∈ X → F.eval₂ (aeval x).toRingHom z = 0 := by
  classical
  by_contra! hno
  let A := {F : Polynomial (Polynomial ℤ) // F.coeff 0 ≠ 0}
  have : Nonempty A := ⟨1, by simp⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat A
  let P (i : ℕ) := ∏ j ∈ Finset.range i, (f j).val
  have hP (i : ℕ) : (P i).coeff 0 ≠ 0 := by
    unfold P
    rw [← constantCoeff_apply, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (f j).property
  choose x z hX hne using fun i ↦ hno (P i) (hP i)
  obtain ⟨F, hF, hz⟩ := h x z hX
  obtain ⟨j, hj⟩ := hf ⟨F, hF⟩
  have hlarge : ∀ᶠ i in Ω, j < i :=
    (eventually_gt_atTop j).filter_mono (by
      rw [← Nat.cofinite_eq_atTop]
      exact hyperfilter_le_cofinite)
  obtain ⟨i, hji, hi⟩ := (hlarge.and ((L.relation_iff F x z).mp hz)).exists
  apply hne i
  change eval₂RingHom (aeval (x i)).toRingHom (z i) (P i) = 0
  unfold P
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hji)
  rw [hj]
  exact hi

#print axioms Eval.relation_iff
#print axioms uniform_relation

end PrimeTwists.Hecke
