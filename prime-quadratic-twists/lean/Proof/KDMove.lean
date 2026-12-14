import KDIsogGal

/-!
# Uniform isogenies from the conjugate equations

The five coefficients are algebraic, so the conjugate models form a finite
set. Choose one isogeny from each of these models. Their degrees have a
common bound and their open stabilizers contain one neighbourhood of the
identity. Transporting the action to the original equation then conjugates
the acting Galois element.
-/

noncomputable section
namespace PrimeTwists.Descent
open TauCeti Isogeny WeierstrassCurve.Affine Filter
open scoped Classical WeierstrassCurve Topology

private theorem finite_models (W : WeierstrassCurve Tate.K) :
    (Set.range (fun g : GQ => W.map g.toRingHom)).Finite := by
  have hc : IsLocallyConstant (fun g : GQ => W.map g.toRingHom) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have h (x : Tate.K) : ∀ᶠ g : GQ in 𝓝 u, g x = u x :=
      (IsLocallyConstant.iff_eventually_eq _).mp
        ((Algebra.IsIntegral.isIntegral (R := ℚ) x).isLocallyConstant_apply) u
    filter_upwards [h W.a₁, h W.a₂, h W.a₃, h W.a₄, h W.a₆] with g h₁ h₂ h₃ h₄ h₆
    exact WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆
  let : TopologicalSpace (WeierstrassCurve Tate.K) := ⊥
  let : DiscreteTopology (WeierstrassCurve Tate.K) := ⟨rfl⟩
  apply (isCompact_range ((IsLocallyConstant.iff_continuous _).mp hc)).finite
  exact ⟨inferInstance⟩

private theorem transport_coord (g u : GQ) (x : Tate.K) :
    g ((g⁻¹ * u * g) x) = u (g x) := by
  change (g * (g⁻¹ * u * g)) x = (u * g) x
  rw [mul_assoc g⁻¹, mul_inv_cancel_left]

private theorem transport_model (W : WeierstrassCurve Tate.K) (g u : GQ)
    (hv : W.map (g⁻¹ * u * g).toRingHom = W) :
    (W.map g.toRingHom).map u.toRingHom = W.map g.toRingHom := by
  refine Eq.trans ?_ (congrArg (fun V : WeierstrassCurve Tate.K => V.map g.toRingHom) hv)
  apply WeierstrassCurve.ext <;> exact (transport_coord g u _).symm

private theorem transport_point (W : WeierstrassCurve Tate.K) (g u : GQ)
    (hv : W.map (g⁻¹ * u * g).toRingHom = W) (P : W.toAffine.Point) :
    (galPoint hv P).mapAlong g.toRingHom g.toRingHom.injective =
      galPoint (transport_model W g u hv) (P.mapAlong g.toRingHom g.toRingHom.injective) := by
  rcases P with _ | ⟨x,y,h⟩
  · rw [← Point.zero_def, galPoint, Point.mapAlong_zero, map_zero,
      Point.mapAlong_zero, galPoint, Point.mapAlong_zero, map_zero]
  · rw [galPoint, Point.mapAlong_some, AddEquiv.cast_apply, Point.cast_some hv,
      Point.mapAlong_some, galPoint, Point.mapAlong_some, Point.mapAlong_some,
      AddEquiv.cast_apply, Point.cast_some (transport_model W g u hv), Point.some.injEq]
    exact ⟨transport_coord g u x, transport_coord g u y⟩

/-- One bounded family of isogenies works simultaneously for every
conjugate and every point when the acting element is sufficiently close
to the identity. -/
theorem move_isogenies (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (h : ∀ g : GQ, Nonempty (Isogeny (W.map g.toRingHom).toAffine W.toAffine)) :
    ∃ N : ℕ, ∃ e : ∀ g : GQ, Isogeny (W.map g.toRingHom).toAffine W.toAffine,
      (∀ g, (e g).degree ≤ N) ∧
      ∀ᶠ u : GQ in 𝓝 1, ∀ (g : GQ) (hu : W.map u.toRingHom = W)
        (hv : W.map (g⁻¹ * u * g).toRingHom = W) (P : W.toAffine.Point),
        (e g).toPointHom ((galPoint hv P).mapAlong g.toRingHom g.toRingHom.injective) =
          galPoint hu ((e g).toPointHom (P.mapAlong g.toRingHom g.toRingHom.injective)) := by
  let A := Set.range (fun g : GQ => W.map g.toRingHom)
  let : Fintype A := (finite_models W).fintype
  have : ∀ V : A, V.val.IsElliptic := by
    rintro ⟨_,g,rfl⟩
    infer_instance
  have hall : ∀ V : A, Nonempty (Isogeny V.val.toAffine W.toAffine) := by
    rintro ⟨_,g,rfl⟩
    exact h g
  let φ (V : A) := Classical.choice (hall V)
  let m (g : GQ) : A := ⟨W.map g.toRingHom,g,rfl⟩
  refine ⟨Finset.univ.sup fun V : A => (φ V).degree, fun g => φ (m g), ?_, ?_⟩
  · intro g
    exact Finset.le_sup (f := fun V : A => (φ V).degree) (Finset.mem_univ (m g))
  have near : ∀ᶠ u : GQ in 𝓝 1, ∀ (V : A) (hV : V.val.map u.toRingHom = V.val)
      (hu : W.map u.toRingHom = W) (Q : V.val.toAffine.Point),
      galPoint hu ((φ V).toPointHom Q) = (φ V).toPointHom (galPoint hV Q) :=
    eventually_all.mpr fun V => near_one_isogeny (φ V)
  filter_upwards [near] with u hu g hw hv P
  rw [transport_point W g u hv P]
  exact (hu (m g) (transport_model W g u hv) hw _).symm

#print axioms move_isogenies

end PrimeTwists.Descent
