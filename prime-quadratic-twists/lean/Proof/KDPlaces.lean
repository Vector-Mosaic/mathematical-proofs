import KDPlace
import KDCyclo
import KDLocalLift
import PrimeTwists.TateReductionPlace

/-!
# Compatible finite places

Choose the embedding at each prime to induce the valuation used for the
Tate representation. One and the same local restriction map then captures
the chosen global Frobenius, preserves the inertia congruence, and realizes
a nonsquare action on the roots of unity of odd prime order.
-/

noncomputable section

namespace PrimeTwists.Descent

open TauCeti ValuativeRel IsDedekindDomain NumberField

private theorem frob_integral (p : ℕ) [Fact p.Prime] (x : Tate.K)
    (hx : TateReduction.valuation p x ≤ 1) :
    TateReduction.valuation p (frob p x) ≤ 1 := by
  let w := TateReduction.valuation p
  have hc := TateReduction.valuation_frob p x hx
  have hp : w (x ^ p) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx p
  have h := (w.map_add (frob p x - x ^ p) (x ^ p)).trans (max_le hc.le hp)
  rwa [sub_add_cancel] at h

attribute [-instance] DivisionRing.toRatAlgebra in
section

section Local

variable (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} [Fact p.Prime]
local notation "Fᵥ" => v.adicCompletion ℚ
local notation "Ω" => AlgebraicClosure Fᵥ

private theorem frob_loc_range (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure Fᵥ)
    (h : ∀ x, valuation Ω (loc_ι τ x) ≤ 1 ↔ TateReduction.valuation p x ≤ 1) :
    frob p ∈ (loc τ).range := by
  have hd : DenseRange (algebraMap ℚ Fᵥ) := v.denseRange_algebraMap ℚ
  obtain ⟨g, hg⟩ := local_lift_of_dense (F := Fᵥ) hd (loc_ι τ) (frob p)
    (fun x hx ↦ (h _).mpr (frob_integral p x ((h _).mp hx)))
  refine ⟨absoluteGaloisGroupRestrictEquiv Fᵥ g, AlgEquiv.ext fun x ↦ ?_⟩
  exact (loc_ι τ).injective ((loc_ι_act τ g x).trans (hg x))

private theorem local_properties (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = p)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure Fᵥ)
    (h : ∀ x, valuation Ω (loc_ι τ x) ≤ 1 ↔ TateReduction.valuation p x ≤ 1)
    (hs : ∀ x, valuation Ω (loc_ι τ x) < 1 ↔ TateReduction.valuation p x < 1) :
    let w := TateReduction.valuation p
    frob p ∈ (loc τ).range ∧
    (∀ g ∈ sepInertia Fᵥ, ∀ x : Tate.K, w x ≤ 1 → w (loc τ g x - x) < 1) ∧
    (p ≠ 2 → ∃ g ∈ sepInertia Fᵥ, ∃ a : ZMod p, ¬ IsSquare a ∧
      ∀ z : Tate.K, z ^ p = 1 → loc τ g z = z ^ a.val) := by
  refine ⟨frob_loc_range v τ h, fun g hg x hx ↦ (hs _).mp
    (loc_inertia τ g hg x ((h x).mpr hx)), fun hp ↦ ?_⟩
  obtain ⟨s, hs', a, ha, hsa⟩ := inertia_nonsquare v hp hv
  refine ⟨absoluteGaloisGroupRestrictEquiv Fᵥ s, ⟨s, hs', rfl⟩, a, ha, fun z hz ↦ ?_⟩
  have hz' : (loc_ι τ z) ^ p = 1 := by rw [← map_pow, hz, map_one]
  exact (loc_ι τ).injective (((loc_ι_act τ s z).trans (hsa _ hz')).trans
    (map_pow (loc_ι τ) z a.val).symm)

end Local

/-- Choose compatible embeddings simultaneously at all finite places of ℚ. -/
theorem places :
    ∃ τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
        SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ),
      ∀ v,
        let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
        letI : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
        let w := TateReduction.valuation p
        frob p ∈ (loc (τ v)).range ∧
        (∀ g ∈ sepInertia (v.adicCompletion ℚ), ∀ x : Tate.K,
          w x ≤ 1 → w (loc (τ v) g x - x) < 1) ∧
        (p ≠ 2 → ∃ g ∈ sepInertia (v.adicCompletion ℚ), ∃ a : ZMod p, ¬ IsSquare a ∧
          ∀ z : Tate.K, z ^ p = 1 → loc (τ v) g z = z ^ a.val) := by
  let p (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
  have (v : HeightOneSpectrum (𝓞 ℚ)) : Fact (p v).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  -- The localization and Kummer maps use the completion's algebra
  -- structure. Match it to the one given by rational casts.
  have hmatch (v : HeightOneSpectrum (𝓞 ℚ)) :
      let w := TateReduction.valuation (p v)
      ∃ τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ),
        (∀ x, valuation (AlgebraicClosure (v.adicCompletion ℚ)) (loc_ι τ x) ≤ 1 ↔ w x ≤ 1) ∧
        (∀ x, valuation (AlgebraicClosure (v.adicCompletion ℚ)) (loc_ι τ x) < 1 ↔ w x < 1) := by
    have ha : HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v =
        (DivisionRing.toRatAlgebra : Algebra ℚ (v.adicCompletion ℚ)) := Subsingleton.elim _ _
    rw [ha]
    exact exists_loc_ι v (TateReduction.valuation (p v)) (TateReduction.valuation_prime (p v))
  choose τ h hs using hmatch
  exact ⟨τ, fun v ↦ local_properties v (p := p v) rfl (τ v) (h v) (hs v)⟩

end

#print axioms places

end PrimeTwists.Descent
