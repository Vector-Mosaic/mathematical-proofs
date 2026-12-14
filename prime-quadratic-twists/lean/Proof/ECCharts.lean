import ECPairLocus
import ECSpread
import ECProjectiveValue
import ECValues

/-!
# Rational maps on cyclic pairs in homogeneous coordinates

A chart is a triple of integral polynomials in the five coefficients
and the two affine coordinates of the marked point. Common zeros are
allowed on each chart separately. The charts together cover the pairs
over the complex numbers. Only characteristic-zero properties occur
in the definition of a parametrization.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

abbrev Chart := Fin 3 → Poly

def atTriple {K : Type} [CommRing K] (c : Chart) (z : Fin 7 → K) : Fin 3 → K :=
  fun i => MvPolynomial.eval₂ (Int.castRingHom K) z (c i)

def Shows (S : Set Chart) {K : Type} [Field K] (W : WeierstrassCurve K)
    (T : W.toAffine.Point) {V : WeierstrassCurve K} (P : V.toAffine.Point) : Prop :=
  ∀ c ∈ S, atTriple c (tuple W T) ≠ 0 → Represents P (atTriple c (tuple W T))

def Covers (S : Set Chart) (n : ℕ) (K : Type) [Field K] [DecidableEq K] : Prop :=
  ∀ (W : WeierstrassCurve K) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = n → ∃ c ∈ S, atTriple c (tuple W T) ≠ 0

structure Parameter (B : ShortCurve) (n : ℕ) where
  charts : Set Chart
  covers : Covers charts n ℂ
  value : ∀ W : WeierstrassCurve ℂ, [W.IsElliptic] →
    W.toAffine.Point → (B.model⁄ℂ).toAffine.Point
  regular : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = n → Shows charts W T (value W T)
  generator : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = n → ∀ k : ℕ, k.Coprime n → value W (k • T) = value W T
  iso : ∀ (V W : WeierstrassCurve ℂ) [V.IsElliptic] [W.IsElliptic]
    (e : Isogeny V.toAffine W.toAffine), e.degree = 1 →
      ∀ T, addOrderOf T = n → value W ((Hom.ofIsogeny e).pointMap T) = value V T

variable {K L : Type} [Field K] [Field L] {n : ℕ} {S : Set Chart}

theorem Shows.unique [DecidableEq K] (h : Covers S n K)
    {W V : WeierstrassCurve K} [W.IsElliptic] {T : W.toAffine.Point} (ht : addOrderOf T = n)
    {P Q : V.toAffine.Point} (ha : Shows S W T P) (hb : Shows S W T Q) : P = Q := by
  obtain ⟨c,hc,he⟩ := h W T ht
  exact (ha c hc he).unique (hb c hc he)

theorem map_triple {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (c : Chart) (z : Fin 7 → R) :
    f ∘ atTriple c z = atTriple c (f ∘ z) := by
  funext i
  unfold atTriple
  rw [Function.comp_apply, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom R')]

theorem map_tuple (f : K →+* L) (W : WeierstrassCurve K) (T : W.toAffine.Point) :
    f ∘ tuple W T = tuple (W.map f) (T.mapAlong f f.injective) := by
  funext i
  cases T <;> fin_cases i <;> simp [tuple,coords, Point.mapAlong] <;> exact map_zero f

theorem map_nonzero (f : K →+* L) (z : Fin 3 → K) : f ∘ z ≠ 0 ↔ z ≠ 0 := by
  apply not_congr
  constructor
  · intro h; funext i; exact f.injective ((congrFun h i).trans (map_zero f).symm)
  · rintro rfl; funext i; exact map_zero f

theorem spread_cover [NeZero n] (h : Covers S n ℂ) :
    ∃ b : ℕ, b ≠ 0 ∧ ∀ (K : Type) [Field K] [DecidableEq K], (b : K) ≠ 0 → Covers S n K := by
  obtain ⟨A,d,ha⟩ := pair_locus n
  let Z : Set Poly := A ∪ {f | ∃ c ∈ S, ∃ i : Fin 3, f = c i}
  have hc (z : Fin 7 → ℂ) (hz : ∀ f ∈ Z, MvPolynomial.eval₂ (Int.castRingHom ℂ) z f = 0) :
      MvPolynomial.eval₂ (Int.castRingHom ℂ) z d = 0 := by
    by_contra he
    obtain ⟨W,_,T,ht,rfl⟩ := (ha ℂ z).mp ⟨fun f hf => hz f (.inl hf),he⟩
    obtain ⟨c,hm,hn⟩ := h W T ht
    exact hn (funext fun i => hz (c i) (.inr ⟨c,hm,i,rfl⟩))
  obtain ⟨b,hb,h⟩ := spread Z d hc
  refine ⟨b,hb,?_⟩
  intro K _ _ hb' W _ T ht
  by_contra! hn
  obtain ⟨he,hd⟩ := (ha K (tuple W T)).mpr ⟨W,inferInstance,T,ht,rfl⟩
  apply hd
  apply h K hb'
  rintro f (hf|⟨c,hc,i,rfl⟩)
  · exact he f hf
  · exact congrFun (hn c hc) i

#print axioms spread_cover

end PrimeTwists.Elliptic.Specialize
