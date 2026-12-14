import QRLocal
import QRGrid
import KDPlaces
import KDFibre
import KDBound

/-!
# A local relation and an order bound at two auxiliary primes

Use one family of local embeddings throughout. The first prime supplies
a bounded coefficient in a local Kummer relation. At the second prime
the auxiliary cocycle may ramify at the first because that local Kummer
class is zero. The inertia element is fixed before choosing the cocycle.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti ValuativeRel IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

attribute [-instance] DivisionRing.toRatAlgebra in
section

private def embeddings : ∀ v : HeightOneSpectrum (𝓞 ℚ),
    SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) :=
  Classical.choose places

/-- The rational point has zero local Kummer class at p at level 2^j.
The local embedding is the same for every use of this predicate. -/
def KilledAt (E : ShortCurve) (j p : ℕ) (R : E.model.toAffine.Point) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v).1 = p →
    E.model.torsionRes (embeddings v) (2^j)
      (E.model.kummerMap (2^j) (Nat.cast_ne_zero.mpr (by positivity)).isUnit R) = 0

private theorem place_at (p : ℕ) [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ),
      (Rat.HeightOneSpectrum.primesEquiv v).1 = p ∧
      frob p ∈ Set.range (loc (embeddings v)) ∧
      ∃ ι : GQ, ι ∈ Set.range (loc (embeddings v)) ∧ Inr p ι ∧
        ∃ a : ZMod p, ¬ IsSquare a ∧ ∀ z : Tate.K, z ^ p = 1 → ι z = z ^ a.val := by
  obtain ⟨v,hv⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v).1 = p :=
    ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp.out⟩,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)⟩
  subst p
  obtain ⟨hf,hi,hk⟩ := Classical.choose_spec places v
  obtain ⟨g,hg,a,ha,ha'⟩ := hk hp₂
  exact ⟨v,rfl,hf,loc (embeddings v) g,⟨g,rfl⟩,hi g hg,a,ha,ha'⟩

theorem inertia_witness (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ ι : GQ, Inr p ι ∧ ∃ a : ZMod p, ¬ IsSquare a ∧
      ∀ z : Tate.K, z ^ p = 1 → ι z = z ^ a.val := by
  obtain ⟨_,_,_,ι,_,hi,h⟩ := place_at p hp
  exact ⟨ι,hi,h⟩

private theorem odd_place {v : HeightOneSpectrum (𝓞 ℚ)} {p : ℕ}
    [hp : Fact p.Prime] (hv : (Rat.HeightOneSpectrum.primesEquiv v).1 = p) (hp₂ : p ≠ 2)
    (j : ℕ) : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ 2^j := by
  rw [hv]
  intro h
  exact ((Nat.dvd_prime Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h)).elim hp.out.ne_one hp₂

/-- At the first prime, the coefficient on R is positive and bounded
independently of the exponent j. -/
theorem first_relation (E : ShortCurve) (j : ℕ) (R Y : E.model.toAffine.Point)
    (T : Tate.Points E.model) (hT : (2^j : ℕ) • T = Tate.rational E.model Y)
    (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2)
    (hσ2 : ∀ P : Tate.Points E.model, (2^j : ℕ) • P = 0 →
      Tate.act E.model (frob p * frob p) P = P)
    (hfix : Nat.card {P : Tate.Points E.model // (2^j : ℕ) • P = 0 ∧
      Tate.act E.model (frob p) P = P} ≤ 2 * 2^j)
    (C : ℕ) (hC : C ≠ 0)
    (hord : 2^j ∣ C * addOrderOf (Tate.act E.model (frob p * frob p) T - T)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 2*C ∧ ∃ d : ℤ, KilledAt E j p (k • R + d • Y) := by
  obtain ⟨v,hv,hσ,_⟩ := place_at p hp₂
  obtain ⟨k,hk,hk',d,hd⟩ := local_dependence E.model (2^j) (by positivity) Y R T hT v
    (odd_place hv hp₂ j) (embeddings v) (frob p) hσ hσ2 hfix C hC hord
  refine ⟨k,hk,hk',d,?_⟩
  intro u hu
  have huv : u = v := Rat.HeightOneSpectrum.primesEquiv.injective
    (Subtype.ext (hu.trans hv.symm))
  subst u
  exact hd

/-- At the second prime choose a single inertia element with nonsquare
cyclotomic exponent. For every admissible cocycle its reduction gives the
auxiliary order in the same global bound. -/
theorem second_bound (E : ShortCurve) (j p q : ℕ) [Fact q.Prime]
    (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (2^j : ℕ) • T = Tate.rational E.model R) (hk : KilledAt E j p R)
    (t : Fibre E q) (ht : UnramRed t)
    (H : Subgroup GQ) [H.Normal] (ho : IsOpen (H : Set GQ))
    (hmem : ∀ g : GQ, Inr q g → g ∈ H)
    (b : ℕ) (hb : UniformAt E.model b) (hb0 : b ≠ 0)
    (hσ2 : ∀ P : Tate.Points E.model, (2^j : ℕ) • P = 0 →
      Tate.act E.model (frob q * frob q) P = P)
    (hfix : Nat.card {P : Tate.Points E.model // (2^j : ℕ) • P = 0 ∧
      Tate.act E.model (frob q) P = P} ≤ 2 * 2^j) :
    ∃ ι : H, Inr q ι ∧
      (∃ a : ZMod q, ¬ IsSquare a ∧ ∀ z : Tate.K, z ^ q = 1 → (ι : GQ) z = z ^ a.val) ∧
      ∀ w : GQ → Tate.Points E.model, IsLocallyConstant w →
        (∀ x y, w (x * y) = w x + Tate.act E.model x (w y)) →
        ∀ β : Tate.Points E.model, (∀ g, (2^j : ℕ) • w g = Tate.act E.model g β - β) →
        (∀ r : ℕ, ∀ [Fact r.Prime], r ≠ p → r ≠ q → ∀ h : H, Inr r h → w h = 0) →
        addOrderOf (Tate.act E.model (frob q * frob q) T - T) ^ 2 * addOrderOf (t.red (w ι)) ≤
          2 * (b * H.index) * (2 * 2^j) ^ 2 := by
  obtain ⟨v₀,hv₀,hσ,ι,hι,hi,ha⟩ := place_at q t.odd
  refine ⟨⟨ι,hmem ι hi⟩,hi,ha,?_⟩
  intro w hw hc β hβ hother
  have : H.FiniteIndex := by
    let : DiscreteTopology (GQ ⧸ H) := QuotientGroup.discreteTopology ho
    have : Finite (GQ ⧸ H) := finite_of_compact_of_discrete
    exact H.finiteIndex_of_finite_quotient
  have hpos : 0 < H.index := Subgroup.index_pos
  have hir := ht ι hi
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfix 2))
  refine global_bound_or E.model (2^j) (by positivity) R T hT w hw hc β hβ H H.index
    (dvd_refl _) hpos.ne' embeddings b hb hb0 v₀ (odd_place hv₀ t.odd j) ?_
    (frob q) ι hσ hι hσ2 (inert_red_torsion t hir j) (inert_red_division t hir j R T hT)
    (addOrderOf (t.red (w ι))) ?_
  · intro v hv
    let r := (Rat.HeightOneSpectrum.primesEquiv v).1
    have : Fact r.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    by_cases hr : r = p
    · exact Or.inl (hk v hr)
    right
    intro g hg hgH
    have hrq : r ≠ q := fun h => hv
      (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h.trans hv₀.symm)))
    exact hother r hr hrq ⟨_,hgH⟩ ((Classical.choose_spec places v).2.1 g hg)
  · intro X hX
    rw [← fibre_red_order t _ hX, map_sub, map_sub, hir, sub_self, sub_zero]

#print axioms first_relation
#print axioms second_bound
end
end PrimeTwists.Descent
