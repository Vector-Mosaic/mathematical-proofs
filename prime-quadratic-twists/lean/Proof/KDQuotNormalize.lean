import KDProduct
import ECGoodModel
import ECAway
import ECChangeCoords

/-!
# Normalizing the target abscissa

An affine transformation of the abscissa can be prescribed together
with the first and third Weierstrass coefficients. The kernel product
then supplies such a transformation whose values specialize to Frobenius.
-/

noncomputable section
namespace PrimeTwists.Descent.Quotient

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Elliptic.Specialize
open scoped Classical WeierstrassCurve

private theorem coordinates (V : WeierstrassCurve Tate.K) [V.IsElliptic]
    (a b c l : Tate.K) (hc : c ≠ 0) :
    ∃ (W : WeierstrassCurve Tate.K) (_ : W.IsElliptic) (e : Isogeny V.toAffine W.toAffine),
      W.a₁ = a ∧ W.a₃ = b ∧ e.degree = 1 ∧
      ∀ P, P ≠ 0 → e.toPointHom P ≠ 0 ∧ (e.toPointHom P).xCoord = c * P.xCoord + l := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by decide)
  have hu' : u ≠ 0 := fun h ↦ inv_ne_zero hc (by rw [← hu, h]; norm_num)
  let r := -u^2*l
  let C : VariableChange Tate.K :=
    ⟨Units.mk0 u hu', r, (u*a - V.a₁)/2, (u^3*b - V.a₃ - r*V.a₁)/2⟩
  let e : Isogeny V.toAffine (C • V).toAffine := variableChangeIsogeny C rfl
  have he : e.degree = 1 := degree_variableChangeIsogeny C rfl
  refine ⟨C • V, inferInstance, e, ?_, ?_, he, ?_⟩
  · rw [variableChange_a₁]
    change u⁻¹ * (V.a₁ + 2 * ((u*a - V.a₁)/2)) = a
    field_simp
    ring
  · rw [variableChange_a₃]
    change u⁻¹ ^ 3 * (V.a₃ + r * V.a₁ + 2 * ((u^3*b - V.a₃ - r*V.a₁)/2)) = b
    field_simp
    ring
  intro P hP
  have hn : e.toPointHom P ≠ 0 := by
    have hd := pointMap_dual_pointMap e P
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom, Hom.pointMap_ofIsogeny_eq_toPointHom,
      he, one_smul] at hd
    intro hz
    rw [hz, map_zero] at hd
    exact hP hd.symm
  have hx := ((changed_iff C rfl P hP (e.toPointHom P) hn).mpr rfl).1
  change P.xCoord = u^2 * (e.toPointHom P).xCoord + -u^2*l at hx
  have hu'' : c * u^2 = 1 := by rw [hu, mul_inv_cancel₀ hc]
  refine ⟨hn, ?_⟩
  linear_combination -c * hx - ((e.toPointHom P).xCoord - l) * hu''


variable {B : ShortCurve} {q : ℕ} [Fact q.Prime] {s : Fibre B q}

private theorem translated_product (M : Good s) (G : Finset M.up)
    (hc : G.card = q) (hg : ∀ T ∈ G, M.red T = 0)
    (U P : M.up) (hu : M.red U ≠ 0) (hp : M.red P ≠ 0) :
    ∃ x : s.v.valuationSubring,
      (x : Tate.K) = U.xCoord^q + ∏ T ∈ G, ((P + T).xCoord - U.xCoord) ∧
      residue _ x = (M.red P).xCoord ^ q := by
  obtain ⟨z, _, hz, _, kz, _⟩ := reduce_coords s (W := M.W) U hu
  have h (T : M.up) (hT : T ∈ G) :
      ∃ x : s.v.valuationSubring, (x : Tate.K) = (P + T).xCoord ∧
        residue _ x = (M.red P).xCoord := by
    have hr : M.red (P + T) = M.red P := by rw [map_add, hg T hT, add_zero]
    obtain ⟨x, _, hx, _, kx, _⟩ := reduce_coords s (W := M.W) (P + T) (hr.trans_ne hp)
    exact ⟨x, hx, kx.trans (congrArg Point.xCoord hr)⟩
  choose! x hx kx using h
  refine ⟨z^q + ∏ T ∈ G, (x T - z), ?_, ?_⟩
  · change algebraMap s.v.valuationSubring Tate.K (z^q + ∏ T ∈ G, (x T - z)) = _
    rw [map_add, map_pow, map_prod]
    congr 1
    · exact congrArg (fun t : Tate.K ↦ t^q) hz
    · refine Finset.prod_congr rfl (fun T hT ↦ ?_)
      rw [map_sub]
      exact congrArg₂ (· - ·) (hx T hT) hz
  · rw [map_add, map_pow, map_prod, kz]
    have he : (∏ T ∈ G, residue _ (x T - z)) =
        ∏ _T ∈ G, ((M.red P).xCoord - (M.red U).xCoord) :=
      Finset.prod_congr rfl fun T hT ↦ by rw [map_sub, kx T hT, kz]
    rw [he, Finset.prod_const, hc, ← frobenius_def, ← frobenius_def, map_sub,
      add_sub_cancel, frobenius_def]

theorem normalized (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = q)
    (hk : ∀ T, φ.toPointHom T = 0 → M.red T = 0)
    (U : M.up) (hu : M.red U ≠ 0) (a b : Tate.K) :
    ∃ (W : WeierstrassCurve Tate.K) (_ : W.IsElliptic) (e : Isogeny V.toAffine W.toAffine),
      W.a₁ = a ∧ W.a₃ = b ∧ e.degree = 1 ∧ ∀ P, M.red P ≠ 0 →
      e.toPointHom (φ.toPointHom P) ≠ 0 ∧
      ∃ x : s.v.valuationSubring, (x : Tate.K) = (e.toPointHom (φ.toPointHom P)).xCoord ∧
        residue _ x = (M.red P).xCoord ^ q := by
  obtain ⟨c, hc, h⟩ := kernel_product φ U (mt (hk U) hu)
  obtain ⟨W, hW, e, h₁, h₃, he, hn⟩ :=
    coordinates V a b c (U.xCoord^q - c * (φ.toPointHom U).xCoord) hc
  refine ⟨W, hW, e, h₁, h₃, he, ?_⟩
  intro P hp
  have hφ := mt (hk P) hp
  obtain ⟨h₀, hx⟩ := hn _ hφ
  let G := (φ.finite_setOf_toPointHom_eq 0).toFinset
  have hcard : G.card = q := by
    exact (Set.ncard_eq_toFinset_card _ (φ.finite_setOf_toPointHom_eq 0)).symm.trans
      ((φ.ncard_fiber_toPointHom_eq_degree 0).trans hd)
  have hg : ∀ T ∈ G, M.red T = 0 :=
    fun T hT ↦ hk T ((Set.Finite.mem_toFinset _).mp hT)
  obtain ⟨x, hz, hr⟩ := translated_product M G hcard hg U P hu hp
  refine ⟨h₀, x, ?_, hr⟩
  rw [hz, hx]
  unfold G
  rw [h P hφ]
  ring

end PrimeTwists.Descent.Quotient
