import XBase

/-!
# Multiplication of a map given by integral charts

Retain both homogeneous addition laws for each pair of charts. Their
homogeneity makes any chart with a vanishing input vanish as well.
At a pair of valid input representatives at least one law is nonzero.
-/

noncomputable section
namespace PrimeTwists.Marked11

open Elliptic.Specialize WeierstrassCurve WeierstrassCurve.Projective
open scoped Classical WeierstrassCurve WeierstrassCurve.Projective

private def law {R : Type} [CommRing R] (j : Bool) (C : Projective R)
    (r t : Fin 3 → R) : Fin 3 → R :=
  if j then C.addXYZ r t else C.dblAddXYZ r t

private def integral : Projective Elliptic.Specialize.Poly := ⟨0, 0, 0, -432, 8208⟩

private theorem law_eval (j : Bool) (c d : Chart) (z : Fin 7 → ℂ) :
    atTriple (law j integral c d) z =
      law j (E.model⁄ℂ).toProjective (atTriple c z) (atTriple d z) := by
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z
  have hm : integral.map ψ = (E.model⁄ℂ).toProjective := by
    change (⟨0, 0, 0, -432, 8208⟩ : WeierstrassCurve Elliptic.Specialize.Poly).map ψ =
      E.model⁄ℂ
    apply WeierstrassCurve.ext <;> norm_num [E, ShortCurve.model, WeierstrassCurve.baseChange, map_ofNat]
  change ψ ∘ law j integral c d = law j _ (ψ ∘ c) (ψ ∘ d)
  rw [← hm]
  cases j
  · exact (map_dblAddXYZ ψ c d).symm
  · exact (map_addXYZ ψ c d).symm

private theorem law_ne {j : Bool} {C : Projective ℂ} {r t : Fin 3 → ℂ}
    (h : law j C r t ≠ 0) : r ≠ 0 ∧ t ≠ 0 := by
  have hs (a b : ℂ) : law j C (a • r) (b • t) = (a * b) ^ 2 • law j C r t := by
    cases j
    · exact dblAddXYZ_smul r t a b
    · exact addXYZ_smul r t a b
  constructor
  · intro hr
    apply h
    simpa [hr] using hs 0 1
  · intro ht
    apply h
    simpa [ht] using hs 1 0

variable {P Q : (E.model⁄ℂ).toAffine.Point} {r t : Fin 3 → ℂ}

private theorem law_nonsingular (hr : Represents P r) :
    (E.model⁄ℂ).toProjective.Nonsingular r := by
  rw [← nonsingularLift_iff, ← Represents.iff_class.mp hr]
  exact P.toProjective.nonsingular

private theorem law_covers (hr : Represents P r) (ht : Represents Q t) :
    ∃ j : Bool, law j (E.model⁄ℂ).toProjective r t ≠ 0 := by
  rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero (law_nonsingular hr)
      (law_nonsingular ht) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

private theorem law_shows (hr : Represents P r) (ht : Represents Q t)
    {j : Bool} (h : law j (E.model⁄ℂ).toProjective r t ≠ 0) :
    Represents (P + Q) (law j (E.model⁄ℂ).toProjective r t) := by
  apply Represents.iff_class.mpr
  change ((Projective.Point.toAffineAddEquiv (E.model⁄ℂ).toProjective).symm
    (P + Q)).point = _
  rw [map_add, Projective.Point.add_point]
  change (E.model⁄ℂ).toProjective.addMap P.toProjective.point Q.toProjective.point = _
  rw [Represents.iff_class.mp hr, Represents.iff_class.mp ht, addMap_eq]
  cases j
  · exact (Quotient.sound (dblAddXYZ_equiv_add (law_nonsingular hr)
      (law_nonsingular ht) h)).symm
  · rw [add_of_addXYZ_ne_zero (show (E.model⁄ℂ).toProjective.addXYZ r t ≠ 0 from h)]
    rfl

/-- A family of integral charts for a marked point gives such a family
for each natural multiple, including the constant map to the origin. -/
theorem nsmul_charts {n : ℕ} {S : Set Chart}
    (F : ∀ W : WeierstrassCurve ℂ, W.toAffine.Point → (E.model⁄ℂ).toAffine.Point)
    (hc : Covers S n ℂ)
    (hr : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      addOrderOf T = n → Shows S W T (F W T))
    (k : ℕ) :
    ∃ S' : Set Chart, Covers S' n ℂ ∧
      ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
        addOrderOf T = n → Shows S' W T (k • F W T) := by
  induction k with
  | zero =>
    let o : Chart := ![0, 1, 0]
    refine ⟨{o}, ?_, ?_⟩
    · intro W _ T _
      refine ⟨o, Set.mem_singleton _, fun h => ?_⟩
      simpa [o, atTriple] using congrFun h 1
    · intro W _ T _ c hc' _
      obtain rfl : c = o := Set.mem_singleton_iff.mp hc'
      simp [o, atTriple]
  | succ k ih =>
    obtain ⟨A, ha, hs⟩ := ih
    refine ⟨{u | ∃ c ∈ A, ∃ d ∈ S, ∃ j : Bool, u = law j integral c d}, ?_, ?_⟩
    · intro W _ T ht
      obtain ⟨c, hca, hcn⟩ := ha W T ht
      obtain ⟨d, hds, hdn⟩ := hc W T ht
      obtain ⟨j, hj⟩ := law_covers (hs W T ht c hca hcn) (hr W T ht d hds hdn)
      refine ⟨_, ⟨c, hca, d, hds, j, rfl⟩, ?_⟩
      rwa [law_eval]
    · rintro W _ T ht _ ⟨c, hca, d, hds, j, rfl⟩ hn
      rw [law_eval] at hn ⊢
      obtain ⟨hcn, hdn⟩ := law_ne hn
      rw [succ_nsmul]
      exact law_shows (hs W T ht c hca hcn) (hr W T ht d hds hdn) hn

#print axioms nsmul_charts

end PrimeTwists.Marked11
