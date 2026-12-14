import SBBase
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence

/-!
# Evaluation of localized Selmer relations

Lift a relation of local cohomology classes to a relation of cocycles
up to a coboundary. This gives a Frobenius test on torsion, and an
inertia test after good reduction. The local embedding for the second
test can be chosen independently since restriction on H¹ is intrinsic.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Descent TauCeti TauCeti.ContCohomology ValuativeRel
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve
attribute [-instance] DivisionRing.toRatAlgebra in
section


/-- At a prescribed rational place there is an embedding whose local
restriction contains every element of the chosen global inertia group. -/
theorem exists_place_inr (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} [Fact q.Prime]
    (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = q) :
    ∃ τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ),
      ∀ g : GQ, Inr q g → g ∈ Set.range (loc τ) := by
  let F := v.adicCompletion ℚ
  let Ω := AlgebraicClosure F
  let w := TateReduction.valuation q
  have hm : ∃ τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ),
      ∀ x, valuation (AlgebraicClosure (v.adicCompletion ℚ)) (loc_ι τ x) ≤ 1 ↔ w x ≤ 1 := by
    have ha : HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v =
        (DivisionRing.toRatAlgebra : Algebra ℚ (v.adicCompletion ℚ)) := Subsingleton.elim _ _
    rw [ha]
    obtain ⟨τ, h, _⟩ := exists_loc_ι v w (by rw [hv]; exact TateReduction.valuation_prime q)
    exact ⟨τ,h⟩
  obtain ⟨τ, hτ⟩ := hm
  refine ⟨τ, fun g hg => ?_⟩
  have h (x : Tate.K) (hx : valuation Ω (loc_ι τ x) ≤ 1) :
      valuation Ω (loc_ι τ (g x)) ≤ 1 := by
    have hx' := (hτ x).mp hx
    apply (hτ _).mpr
    have he := w.map_add_le (hg _ hx').le hx'
    rwa [sub_add_cancel] at he
  obtain ⟨s,hs⟩ := local_lift_of_dense (F := F) (v.denseRange_algebraMap ℚ) (loc_ι τ) g h
  refine ⟨absoluteGaloisGroupRestrictEquiv F s, AlgEquiv.ext fun x => ?_⟩
  exact (loc_ι τ).injective ((loc_ι_act τ s x).trans (hs x))


variable {E : ShortCurve} {m : ℕ} {z : GQ → Tate.Points E.model}

/-- An equality of local H¹ classes lifts to a coboundary on geometric
torsion, even when the test element comes from a different embedding. -/
theorem Sel.test_relation (hz : Sel E m z)
    (u : GQ → Tate.Points E.model) (hu : IsLocallyConstant u)
    (hc : ∀ g h, u (g*h) = u g + Tate.act E.model g (u h)) (ht : ∀ g, m • u g = 0)
    (v : HeightOneSpectrum (𝓞 ℚ)) (i j : ℤ)
    (he : i • E.model.torsionRes (placesQ v) m (globalClass E.model m u hu hc ht) =
      j • E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor))
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (g : GQ) (hg : g ∈ Set.range (loc τ)) :
    ∃ X : Tate.Points E.model, m • X = 0 ∧
      i • u g - j • z g = Tate.act E.model g X - X := by
  obtain ⟨σ,rfl⟩ := hg
  rw [E.model.torsionRes_eq_torsionRes (placesQ v) τ, torsionRes_globalClass,
    torsionRes_globalClass, ← map_zsmul, ← map_zsmul] at he
  obtain ⟨P,hP⟩ := mem_B1_iff.mp (H1pi_eq_iff.mp he)
  specialize hP σ
  obtain ⟨X,hX,hPX⟩ := locPoint_torsion E.model τ m hz.pos P
    (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
  refine ⟨X, hX, locPoint_injective E.model τ ?_⟩
  rw [map_sub, map_zsmul, map_zsmul, map_sub, locPoint_act, hPX]
  have h := congrArg Subtype.val hP
  simp only [AddSubgroup.coe_zsmul, AddSubgroup.coe_sub, Pi.sub_apply, Pi.smul_apply,
    coe_smul_torsionCoeff] at h
  exact h.symm


/-- If the square of Frobenius fixes all torsion, evaluation there is an
order lower bound for the local class. -/
theorem Sel.frob_order_le (hz : Sel E m z)
    (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = q)
    (hq : ¬ q ∣ m) (hsq : Quiet E m (frob q * frob q)) :
    addOrderOf (z (frob q * frob q)) ≤ addOrderOf
      (E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor)) := by
  subst q
  let a := E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor)
  have := adic_h1_finite v (E.model⁄(v.adicCompletion ℚ)) m hq
  apply Nat.le_of_dvd (addOrderOf_pos a)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  obtain ⟨σ,hσ⟩ := (Classical.choose_spec places v).1
  obtain ⟨X,hX,he⟩ := hz.test_relation z hz.lc hz.coc hz.tor v (addOrderOf a) 0
    (by rw [zero_zsmul, natCast_zsmul]; exact addOrderOf_nsmul_eq_zero a)
    (placesQ v) _ ⟨σ * σ, by rw [map_mul, show loc (placesQ v) σ = _ from hσ]⟩
  rw [natCast_zsmul, zero_zsmul, sub_zero, hsq X hX, sub_self] at he
  exact he

/-- On inertia reduction discards the coboundary. If the Selmer cocycle
vanishes there, a local relation annihilates the reduced auxiliary value. -/
theorem Sel.inr_order_dvd (hz : Sel E m z)
    (u : GQ → Tate.Points E.model) (hu : IsLocallyConstant u)
    (hc : ∀ g h, u (g*h) = u g + Tate.act E.model g (u h)) (hu₀ : ∀ g, m • u g = 0)
    (v : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} [Fact q.Prime]
    (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = q)
    (t : Fibre E q) (ht : UnramRed t)
    (ι : GQ) (hi : Inr q ι) (hzi : z ι = 0)
    (N : ℕ) (i j : ℤ)
    (he : i • E.model.torsionRes (placesQ v) m (N • globalClass E.model m u hu hc hu₀) =
      j • E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor)) :
    (addOrderOf (N • t.red (u ι)) : ℤ) ∣ i := by
  obtain ⟨τ,hτ⟩ := exists_place_inr v hv
  obtain ⟨X,_,he'⟩ := hz.test_relation u hu hc hu₀ v (i * (N : ℤ)) j
    (by rw [mul_smul, natCast_zsmul, ← map_nsmul]; exact he) τ ι (hτ ι hi)
  have hr := congrArg t.red he'
  rw [hzi, zsmul_zero, sub_zero, map_zsmul, map_sub, ht ι hi, sub_self, mul_smul,
    natCast_zsmul] at hr
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hr

#print axioms exists_place_inr
#print axioms Sel.test_relation
#print axioms Sel.frob_order_le
#print axioms Sel.inr_order_dvd

end
end PrimeTwists.ShaProof
