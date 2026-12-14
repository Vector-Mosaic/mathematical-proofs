import SGlobalEval

/-!
# Local size bounds for a Selmer class

At every finite place the Selmer condition supplies a local Kummer
representative. Where the class vanishes the auxiliary class need not
be Kummer. Reciprocity and the perfect pairing then control their
multiples at one exceptional place.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent TauCeti TauCeti.ContCohomology ValuativeRel
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve
attribute [-instance] DivisionRing.toRatAlgebra in
section

variable {E : ShortCurve} {m : ℕ} {z : GQ → Tate.Points E.model}


/-- A Selmer class and the doubled auxiliary class are orthogonal at the
exceptional place. Count the translates there by the perfect pairing. -/
theorem Sel.size_or (hz : Sel E m z)
    (a : H1 (AbsoluteGaloisGroup ℚ) (E.model.TorsionCoeff m))
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ m)
    (ha : ∀ v, v ≠ v₀ →
      E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor) = 0 ∨
      E.model.torsionRes (placesQ v) m a ∈
        ((E.model⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr hz.pos.ne').isUnit).range)
    (d : ℕ) (hd : ∀ i j : ℤ, i • E.model.torsionRes (placesQ v₀) m (2 • a) =
      j • E.model.torsionRes (placesQ v₀) m (globalClass E.model m z hz.lc hz.coc hz.tor) →
      (d : ℤ) ∣ i) :
    addOrderOf (E.model.torsionRes (placesQ v₀) m
      (globalClass E.model m z hz.lc hz.coc hz.tor)) ^ 2 * d ≤
        Nat.card (H0 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
          ((E.model⁄(v₀.adicCompletion ℚ)).TorsionCoeff m)) ^ 2 := by
  have hu : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr hz.pos.ne').isUnit
  have hv : IsUnit (m : v₀.adicCompletion ℚ) := (Nat.cast_ne_zero.mpr hz.pos.ne').isUnit
  have := adic_h1_finite v₀ (E.model⁄(v₀.adicCompletion ℚ)) m hp
  rw [← adic_h1_card v₀ (E.model⁄(v₀.adicCompletion ℚ)) m hp]
  refine pairing_size hz.pos.ne' _
    ((E.model⁄(v₀.adicCompletion ℚ)).localTateWeilPairing_bijective m hv) _ _ ?_ ?_ d hd
  · obtain ⟨Q,hQ⟩ := hz.local_mem v₀
    rw [← hQ, localTateWeilPairing_kummerMap_kummerMap_eq_zero]
  · refine reciprocity_of_orthogonal E.model m hu
      (globalClass E.model m z hz.lc hz.coc hz.tor) a placesQ
      (fun _ => IsSepClosed.lift) v₀ ?_
    intro v hv'
    rcases ha v hv' with hz' | ⟨P,hP⟩
    · rw [hz', map_zero]
    · obtain ⟨Q,hQ⟩ := hz.local_mem v
      rw [← hP, ← hQ, localTateWeilPairing_kummerMap_kummerMap_eq_zero]

private theorem inert_square {χ : GQ →* ℤˣ} {q : ℕ} (hin : Inert E χ m q) :
    Quiet E m (frob q * frob q) := by
  obtain ⟨u,hu⟩ := hin.2.1
  intro X hX
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hs : u * cc * u⁻¹ * (u * cc * u⁻¹) = 1 := by
    rw [mul_assoc (u * cc), mul_assoc u cc u⁻¹, inv_mul_cancel_left, ← mul_assoc,
      mul_assoc u cc, hc, mul_one, mul_inv_cancel]
  rw [Tate.act_mul, hu _ (by rw [← map_nsmul, hX, map_zero]), hu _ hX, ← Tate.act_mul, hs]
  exact WeierstrassCurve.Affine.Point.map_id X

private theorem inert_card (v : HeightOneSpectrum (𝓞 ℚ))
    {q : ℕ} (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = q) (hm : 0 < m)
    {χ : GQ →* ℤˣ} (hin : Inert E χ m q) :
    Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      ((E.model⁄(v.adicCompletion ℚ)).TorsionCoeff m)) ≤ 2 * m := by
  subst q
  obtain ⟨σ,hσ⟩ := (Classical.choose_spec places v).1
  have h := h0_le_fixed E.model (placesQ v) m hm σ
  rw [show loc (placesQ v) σ = _ from hσ] at h
  exact h.trans hin.2.2


/-- Test the Selmer class at the square of Frobenius and the auxiliary
class at a single inertia element, both above the same rational prime. -/
theorem Sel.product_le (hz : Sel E m z)
    (u : GQ → Tate.Points E.model) (hu : IsLocallyConstant u)
    (hc : ∀ g h, u (g*h) = u g + Tate.act E.model g (u h)) (hu₀ : ∀ g, m • u g = 0)
    (N : ℕ) (v₀ : HeightOneSpectrum (𝓞 ℚ)) {q : ℕ} [Fact q.Prime]
    (hv₀ : (Rat.HeightOneSpectrum.primesEquiv v₀).1 = q) (hq : ¬ q ∣ m)
    (ha : ∀ v, v ≠ v₀ →
      E.model.torsionRes (placesQ v) m (globalClass E.model m z hz.lc hz.coc hz.tor) = 0 ∨
      E.model.torsionRes (placesQ v) m (N • globalClass E.model m u hu hc hu₀) ∈
        ((E.model⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr hz.pos.ne').isUnit).range)
    (t : Fibre E q) (ht : UnramRed t) {χ : GQ →* ℤˣ} (hin : Inert E χ m q)
    (ι : GQ) (hi : Inr q ι) (hzi : z ι = 0) :
    addOrderOf (z (frob q * frob q)) ^ 2 * addOrderOf ((2 * N) • t.red (u ι)) ≤
      (2 * m) ^ 2 := by
  have hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ m := hv₀.symm ▸ hq
  have hσ := hz.frob_order_le v₀ hv₀ hq (inert_square hin)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hσ 2)).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_left (inert_card v₀ hv₀ hz.pos hin) 2)
  refine hz.size_or _ v₀ hp ha _ (fun i j hij => ?_)
  apply hz.inr_order_dvd u hu hc hu₀ v₀ hv₀ t ht ι hi hzi _ i j
  rw [mul_smul]
  exact hij

#print axioms Sel.size_or
#print axioms Sel.product_le

end
end PrimeTwists.ShaProof
