import KDEuler
import KDOrder
import KDCong
import KDPrime
import KDDerive
import KDPlaces
import KDObstruction
import KDFibre

/-!
# First layers exclude simultaneous infinite order

Freeze the subgroup, the local multiplier, and the simultaneous detection
constant before choosing a level. The prime at that level admits a single
choice of local embeddings for the Frobenius and inertia evaluations.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti ValuativeRel IsDedekindDomain NumberField
open scoped Classical WeierstrassCurve

private def pointAction (E : ShortCurve) :
    GQ →* Multiplicative (AddAut (Tate.Points E.model)) where
  toFun g := Multiplicative.ofAdd (Tate.act E.model g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext X
    exact WeierstrassCurve.Affine.Point.map_id X
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext X
    exact Tate.act_mul E.model g h X

theorem square_fixed (E : ShortCurve) (j : ℕ) (g u : GQ)
    (he : ∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
      Tate.act E.model g X = Tate.act E.model (u * cc * u⁻¹) X)
    (X : Tate.Points E.model) (hX : (2 ^ j : ℕ) • X = 0) :
    Tate.act E.model (g * g) X = X := by
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hs : u * cc * u⁻¹ * (u * cc * u⁻¹) = 1 := by
    rw [mul_assoc (u * cc), mul_assoc u cc u⁻¹, inv_mul_cancel_left, ← mul_assoc,
      mul_assoc u cc, hc, mul_one, mul_inv_cancel]
  rw [Tate.act_mul, he _ (by rw [← map_nsmul, hX, map_zero]), he _ hX, ← Tate.act_mul, hs]
  exact WeierstrassCurve.Affine.Point.map_id X

attribute [-instance] DivisionRing.toRatAlgebra in
section

private theorem matched_prime (q : ℕ) [hq : Fact q.Prime] (h₂ : q ≠ 2) :
    ∃ (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
        SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
      (v₀ : HeightOneSpectrum (𝓞 ℚ)),
      (Rat.HeightOneSpectrum.primesEquiv v₀).1 = q ∧
      frob q ∈ Set.range (loc (τ v₀)) ∧
      (∃ ι : GQ, ι ∈ Set.range (loc (τ v₀)) ∧ Inr q ι ∧
        ∃ a : ZMod q, ¬ IsSquare a ∧ ∀ z : Tate.K, z ^ q = 1 → ι z = z ^ a.val) ∧
      (∀ v, v ≠ v₀ → ∀ g ∈ sepInertia (v.adicCompletion ℚ),
        ∃ (r : ℕ) (_ : Fact r.Prime), r ≠ q ∧ Inr r (loc (τ v) g)) := by
  obtain ⟨τ, hτ⟩ := places
  obtain ⟨v₀, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v).1 = q :=
    ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, hq.out⟩,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)⟩
  subst q
  obtain ⟨hf, hi, hk⟩ := hτ v₀
  obtain ⟨g, hg, a, ha, haz⟩ := hk h₂
  refine ⟨τ, v₀, rfl, hf, ⟨loc (τ v₀) g, ⟨g, rfl⟩, hi g hg, a, ha, haz⟩, ?_⟩
  intro v hv g hg
  refine ⟨(Rat.HeightOneSpectrum.primesEquiv v).1,
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩, ?_, (hτ v).2.1 g hg⟩
  exact fun h => hv (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

theorem finite_index (H : Subgroup GQ) [H.Normal] (ho : IsOpen (H : Set GQ)) :
    H.FiniteIndex := by
  let : DiscreteTopology (GQ ⧸ H) := QuotientGroup.discreteTopology ho
  have : Finite (GQ ⧸ H) := finite_of_compact_of_discrete
  exact H.finiteIndex_of_finite_quotient

/-- If the sign component has infinite order and the first layers exist,
every rational point of the original curve is torsion. -/
theorem first_layers_torsion (E : ShortCurve) (D : ℤ) (κ : QuadraticAction D) (hD : D < 0)
    (Y : Tate.Points E.model) (hY : addOrderOf Y = 0)
    (ha : ∀ g : GQ, Tate.act E.model g Y = (κ.χ g : ℤ) • Y)
    (hl : FirstLayers E Y κ.χ) (R : E.model.toAffine.Point) : addOrderOf R ≠ 0 := by
  intro hR
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := hl
  have : H.FiniteIndex := finite_index H ho
  have hpos : 0 < H.index := Subgroup.index_pos
  let : Fintype (GQ ⧸ H) := Fintype.ofFinite _
  obtain ⟨M,hM⟩ := eventually_inr_mem H ho
  obtain ⟨b,hb,hb'⟩ := uniform_multiplier E.model
  obtain ⟨C,hC,hp⟩ := simultaneous_primes E D κ hD R hR Y hY ha
  let j := 8 * (b * H.index) * C ^ 3 * H.index
  have hbig : 8 * (b * H.index) * C ^ 3 * H.index < 2 ^ j := Nat.lt_two_pow_self
  obtain ⟨q,hq,hq',h₂,hκ,⟨u,he⟩,hfix,hdiv⟩ := hp j (max N M)
  have : Fact q.Prime := ⟨hq'⟩
  obtain ⟨s,hin,δ,⟨hdl,hds,hdi,hodd⟩,α,hα,hsum,hred⟩ :=
    hN q ((le_max_left _ _).trans_lt hq) hκ
  obtain ⟨τ,v₀,hv,hσ,⟨ι,hι,hi,a,ha',haι⟩,hother⟩ := matched_prime q h₂
  let i : H := ⟨ι, hM q ((le_max_right _ _).trans_lt hq) ι hi⟩
  have hsq := square_fixed E j (frob q) u he
  have hn := frob_congruence E q hq' h₂ u j he
  have htr := fibre_trace_dvd s j (by rw [sq]; exact hsq) hn
  obtain ⟨k,hk⟩ := hn
  obtain ⟨c,hc⟩ := htr
  have hy : Tate.act E.model (frob q * frob q) Y = Y := by
    rw [ha, map_mul, hκ, neg_mul_neg, one_mul, Units.val_one, one_smul]
  obtain ⟨w,β,hw,hwc,hβ,hker,hval⟩ :=
    derived_cocycle H ho (pointAction E) κ.χ hχ δ hdl hds α Y hα ha hk hc hsum
      s.red (s.F (s.red Y)) hred (fibre_trace_eq s Y hy)
  obtain ⟨T,hT⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective
    (n := 2 ^ j) (by norm_num) (Tate.rational E.model R)
  obtain ⟨U,hU⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective (n := 2 ^ j) (by norm_num) Y
  obtain ⟨hdT,hdU⟩ := hdiv T U hT hU
  have hwi : 0 < addOrderOf (s.red (w ι)) ∧ 2 ^ j ∣ C * (H.index * addOrderOf (s.red (w ι))) := by
    change 0 < addOrderOf (s.red (w i)) ∧ 2 ^ j ∣ C * (H.index * addOrderOf (s.red (w i)))
    rw [hval]
    exact fibre_order_bound s hk hc hU hy hdU (hodd i a ha' haι)
  have hp' : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ 2 ^ j := by
    rw [hv]
    intro h
    exact ((Nat.dvd_prime Nat.prime_two).mp (hq'.dvd_of_dvd_pow h)).elim hq'.ne_one h₂
  have hir := hin ι hi
  refine global_obstruction E.model (2 ^ j) (by positivity) R T hT w hw hwc β hβ H H.index
    (dvd_refl _) hpos.ne' τ b hb' hb v₀ hp' ?_ (frob q) ι hσ hι hsq
    (inert_red_torsion s hir j) (inert_red_division s hir j R T hT)
    (addOrderOf (s.red (w ι))) ?_ C (Nat.pos_of_ne_zero hC) hdT hwi.2 hwi.1 hpos hfix hbig
  · intro v hv' g hg hmem
    obtain ⟨r,hr,hrq,higr⟩ := hother v hv' g hg
    exact hker ⟨_, hmem⟩ (hdi r hrq ⟨_, hmem⟩ higr)
  · intro X hX
    rw [← fibre_red_order s _ hX, map_sub, map_sub, hir, sub_self, sub_zero]

#print axioms first_layers_torsion
end
end PrimeTwists.Descent
