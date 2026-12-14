import KDUnramReduction
import KDFormal

/-!
# A uniform annihilator for unramified local cohomology

Over finite unramified extensions, a single factorial takes all points to the
subgroup of nonsingular reduction. Its first cohomology vanishes by successively
solving the reduced and formal cocycles. A change of variables transports the
conclusion back to the original equation.
-/

open ValuativeRel WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical

noncomputable section
namespace PrimeTwists.Descent

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L] [TauCeti.IsUnramified F L] [DecidableEq L]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- A cocycle taking values in E₀ is a coboundary over every finite unramified extension. -/
theorem nonsingular_h1 [IsMinimal 𝒪[F] W]
    (c : Gal(L/F) → (W⁄L).toAffine.Point)
    (hc : ∀ g h, c (g * h) = c g + Point.map g.toAlgHom (c h))
    (hc₀ : ∀ g, c g ∈ (W⁄L).toAffine.nonsingularReduction (valuation L)) :
    ∃ Q : (W⁄L).toAffine.Point, ∀ g : Gal(L/F), c g = Point.map g.toAlgHom Q - Q := by
  obtain ⟨Y,hY⟩ := Unramified.lift W c hc hc₀
  let d := fun g : Gal(L/F) ↦ c g - (Point.map g.toAlgHom Y - Y)
  have hd (g h : Gal(L/F)) : d (g * h) = d g + Point.map g.toAlgHom (d h) := by
    dsimp only [d]
    rw [hc, map_sub, map_sub, Point.map_map]
    change c g + Point.map g.toAlgHom (c h) -
      (Point.map (g.toAlgHom.comp h.toAlgHom) Y - Y) = _
    abel
  obtain ⟨Z, _, hZ⟩ := formal_hilbert90 W d hd hY
  refine ⟨Y + Z, fun g ↦ ?_⟩
  have he := sub_eq_iff_eq_add.mp (hZ g : c g - (Point.map g.toAlgHom Y - Y) = _)
  rw [he, map_add]
  abel

/-- The component index yields a uniform annihilator on a minimal equation. -/
theorem unramified_h1_minimal [IsMinimal 𝒪[F] W]
    (c : Gal(L/F) → (W⁄L).toAffine.Point)
    (hc : ∀ g h, c (g * h) = c g + Point.map g.toAlgHom (c h)) :
    ∃ Q : (W⁄L).toAffine.Point, ∀ g : Gal(L/F),
      (max 4 (W.localMinimalDiscriminantValuation 𝒪[F])).factorial • c g =
        Point.map g.toAlgHom Q - Q := by
  let N := (max 4 (W.localMinimalDiscriminantValuation 𝒪[F])).factorial
  apply nonsingular_h1 W (fun g ↦ N • c g)
  · intro g h
    rw [hc, smul_add, map_nsmul]
  · exact fun g ↦ Unramified.factorial_mem W (c g)

/-- A constant depending only on the base curve kills H¹(L/F,E(L)) for every
finite unramified Galois extension, also for nonminimal equations. -/
theorem unramified_h1 (c : Gal(L/F) → (W⁄L).toAffine.Point)
    (hc : ∀ g h, c (g * h) = c g + Point.map g.toAlgHom (c h)) :
    ∃ Q : (W⁄L).toAffine.Point, ∀ g : Gal(L/F),
      (max 4 (W.localMinimalDiscriminantValuation 𝒪[F])).factorial • c g =
        Point.map g.toAlgHom Q - Q := by
  obtain ⟨C, hC⟩ := W.exists_isMinimal 𝒪[F]
  let e := W.pointEquivVariableChange L C
  have h (g h : Gal(L/F)) :
      e.symm (c (g * h)) = e.symm (c g) + Point.map g.toAlgHom (e.symm (c h)) := by
    dsimp only [e]
    rw [hc, map_add, map_pointEquivVariableChange_symm]
  obtain ⟨Q, hQ⟩ := unramified_h1_minimal (C • W) (fun g ↦ e.symm (c g)) h
  refine ⟨e Q, fun g ↦ ?_⟩
  have he := congrArg e (hQ g)
  rw [localMinimalDiscriminantValuation_smul, map_nsmul, e.apply_symm_apply, map_sub] at he
  exact he.trans (congrArg (· - e Q) (W.map_pointEquivVariableChange L C g.toAlgHom Q).symm)

#print axioms nonsingular_h1
#print axioms unramified_h1_minimal
#print axioms unramified_h1

end PrimeTwists.Descent
