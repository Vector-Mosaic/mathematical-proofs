import KDProduct
import KDQuotMarks

/-!
# Kernel products for an isogeny with injective reduction on its kernel

At a lift of a different nonzero two-torsion point, every factor is a unit.
At a nonzero point reducing to the origin, the identity translation gives
a pole while all other factors remain units.
-/

noncomputable section
namespace PrimeTwists.Hecke.Etale

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Elliptic.Specialize Descent
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
    (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]

private theorem odd_mul {k : ℕ} (ho : Odd k) (U : M.up) (hu : U + U = 0) :
    k • M.red U = M.red U := by
  obtain ⟨m, hm⟩ := ho
  have ht : (2 : ℕ) • M.red U = 0 := by rw [two_nsmul, ← map_add, hu, map_zero]
  refine (congrArg (fun a : ℕ ↦ a • M.red U) hm).trans ?_
  rw [add_nsmul, mul_nsmul, ht, nsmul_zero, one_nsmul, zero_add]

private theorem unit_diff {k : ℕ} (ho : Odd k) (U X : M.up) (hu : M.red U ≠ 0) (ht : U + U = 0)
    (hx : M.red X ≠ 0) (hne : k • M.red X ≠ M.red U) :
    s.v (X.xCoord - U.xCoord) = 1 := by
  have hn : (M.red X).xCoord ≠ (M.red U).xCoord := by
    intro h
    have hm : -M.red U = M.red U :=
      (eq_neg_of_add_eq_zero_left (by rw [← map_add, ht, map_zero] :
        M.red U + M.red U = 0)).symm
    apply hne
    rcases Point.eq_or_eq_neg_of_xCoord_eq hx hu h with h' | h'
    · rw [h', odd_mul M ho U ht]
    · rw [h', hm, odd_mul M ho U ht]
  obtain ⟨x,_,h₁,_,h₂,_⟩ := reduce_coords s (W := M.W) X hx
  obtain ⟨y,_,k₁,_,k₂,_⟩ := reduce_coords s (W := M.W) U hu
  have h : IsUnit (x - y) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_sub, h₂, k₂]
    exact sub_ne_zero.mpr hn)
  rw [← h₁, ← k₁]
  exact (Valuation.valuationSubring.integers s.v).isUnit_iff_valuation_eq_one.mp h

private theorem pole_diff (U X : M.up) (hu : M.red U ≠ 0) (hx : X ≠ 0) (hr : M.red X = 0) :
    1 < s.v (X.xCoord - U.xCoord) := by
  have hp := ((Point.reductionHom_eq_zero_iff s.v X).mp hr).resolve_left hx
  obtain ⟨y,_,hy,_,_,_⟩ := reduce_coords s (W := M.W) U hu
  by_contra! h
  apply hp.not_ge
  have hu' : s.v U.xCoord ≤ 1 := by rw [← hy]; exact y.property
  simpa only [sub_add_cancel] using s.v.map_add_le h hu'

variable (φ : Isogeny M.W.toAffine V.toAffine) (ho : Odd φ.degree)
    (hk : ∀ X, φ.toPointHom X = 0 → M.red X = 0 → X = 0)

private theorem kernel_mul (T : M.up) (h : φ.toPointHom T = 0) :
    φ.degree • M.red T = 0 := by
  rw [← map_nsmul, ← pointMap_dual_pointMap φ,
    Hom.pointMap_ofIsogeny_eq_toPointHom φ, h, Hom.pointMap_zero, map_zero]

include ho

theorem mark_ne_of_odd (U : M.up) (hu : M.red U ≠ 0) (ht : U + U = 0) :
    φ.toPointHom U ≠ 0 := by
  intro h
  exact hu ((odd_mul M ho U ht).symm.trans (kernel_mul M φ _ h))

include hk

/-- The scalar of the kernel product at U simultaneously separates all
other two-torsion markings and detects poles at formal points. -/
theorem scalar_of_odd (U : M.up) (hu : M.red U ≠ 0) (ht : U + U = 0) :
    ∃ c : Tate.K, c ≠ 0 ∧
      (∀ P, M.red P ≠ 0 → P + P = 0 → M.red P ≠ M.red U →
        s.v (c * ((φ.toPointHom P).xCoord - (φ.toPointHom U).xCoord)) = 1) ∧
      (∀ X, X ≠ 0 → M.red X = 0 →
        1 < s.v (c * ((φ.toPointHom X).xCoord - (φ.toPointHom U).xCoord))) := by
  obtain ⟨c,hc,h⟩ := kernel_product φ U (mark_ne_of_odd M φ ho U hu ht)
  let G := (φ.finite_setOf_toPointHom_eq 0).toFinset
  have hG (T : M.up) (hT : T ∈ G) : φ.toPointHom T = 0 :=
    (Set.Finite.mem_toFinset _).mp hT
  refine ⟨c,hc,?_,?_⟩
  · intro P hp hp' hn
    rw [← h P (mark_ne_of_odd M φ ho P hp hp'), map_prod]
    apply Finset.prod_eq_one
    intro T hT
    have hm : φ.degree • M.red (P + T) = M.red P := by
      rw [map_add, nsmul_add, kernel_mul M φ T (hG T hT), add_zero, odd_mul M ho P hp']
    apply unit_diff M ho U _ hu ht _ (hm.trans_ne hn)
    intro he
    rw [he, nsmul_zero] at hm
    exact hp hm.symm
  · intro X hx hr
    have hz : (0 : M.up) ∈ G := (Set.Finite.mem_toFinset _).mpr (map_zero φ.toPointHom)
    have he : φ.toPointHom X ≠ 0 := fun hX ↦ hx (hk X hX hr)
    rw [← h X he, map_prod, ← Finset.mul_prod_erase _ _ hz, add_zero]
    have ho : (∏ T ∈ G.erase 0, s.v ((X + T).xCoord - U.xCoord)) = 1 := by
      apply Finset.prod_eq_one
      intro T hT
      obtain ⟨hn,hmem⟩ := Finset.mem_erase.mp hT
      have hT' := hG T hmem
      have hr' : M.red (X + T) = M.red T := by rw [map_add, hr, zero_add]
      apply unit_diff M ho U _ hu ht
      · rw [hr']
        exact fun h₀ ↦ hn (hk T hT' h₀)
      · rw [hr', kernel_mul M φ T hT']
        exact hu.symm
    rw [ho, mul_one]
    exact pole_diff M U X hu hx hr

omit ho hk

/-- The residue-prime specialization of the odd-degree marking lemma. -/
theorem mark_ne (hd : φ.degree = p) (U : M.up) (hu : M.red U ≠ 0) (ht : U + U = 0) :
    φ.toPointHom U ≠ 0 :=
  mark_ne_of_odd M φ (hd.symm ▸ (Fact.out : p.Prime).odd_of_ne_two s.odd) U hu ht

/-- The residue-prime specialization of the odd-degree product formula. -/
theorem scalar (hd : φ.degree = p)
    (hk : ∀ X, φ.toPointHom X = 0 → M.red X = 0 → X = 0)
    (U : M.up) (hu : M.red U ≠ 0) (ht : U + U = 0) :
    ∃ c : Tate.K, c ≠ 0 ∧
      (∀ P, M.red P ≠ 0 → P + P = 0 → M.red P ≠ M.red U →
        s.v (c * ((φ.toPointHom P).xCoord - (φ.toPointHom U).xCoord)) = 1) ∧
      (∀ X, X ≠ 0 → M.red X = 0 →
        1 < s.v (c * ((φ.toPointHom X).xCoord - (φ.toPointHom U).xCoord))) :=
  scalar_of_odd M φ (hd.symm ▸ (Fact.out : p.Prime).odd_of_ne_two s.odd) hk U hu ht

end PrimeTwists.Hecke.Etale
