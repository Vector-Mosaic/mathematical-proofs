import KDQuotValue

/-!
# Detecting the dual Frobenius from one point

A nonzero point of the kernel of an isogeny of prime degree generates it.
If a formal p-torsion point survives the quotient, its image generates the
dual kernel. Reduction of that one image therefore determines whether the
dual quotient induces Frobenius on the marked pair.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Descent Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]

private theorem kills_prime_kernel (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = p)
    {A : Type} [AddCommGroup A] (f : W.toAffine.Point →+ A) (X : W.toAffine.Point)
    (hx : X ≠ 0) (hk : φ.toPointHom X = 0) (hf : f X = 0) :
    ∀ T, φ.toPointHom T = 0 → f T = 0 := by
  have hx' : p • X = 0 := by
    rw [← hd, ← pointMap_dual_pointMap φ, Hom.pointMap_ofIsogeny_eq_toPointHom φ, hk,
      Hom.pointMap_zero]
  have hc : Nat.card φ.toPointHom.ker = p := φ.card_ker_toPointHom_eq_degree.trans hd
  have : Finite φ.toPointHom.ker := Nat.finite_of_card_ne_zero
    (hc.trans_ne (Fact.out : p.Prime).ne_zero)
  have he : AddSubgroup.zmultiples X = φ.toPointHom.ker := by
    apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hk)
    rw [hc, Nat.card_zmultiples, addOrderOf_eq_prime hx' hx]
  have hle : φ.toPointHom.ker ≤ f.ker := he ▸ AddSubgroup.zmultiples_le.mpr hf
  exact fun T ht => hle (show T ∈ φ.toPointHom.ker from ht)

/-- The reduction kernel on a subgroup of prime order is either the
whole subgroup or the trivial subgroup. -/
theorem prime_kernel_cases (M : Good s) (φ : Isogeny M.W.toAffine V.toAffine)
    (hd : φ.degree = p) :
    (∀ T, φ.toPointHom T = 0 → M.red T = 0) ∨
    (∀ T, φ.toPointHom T = 0 → M.red T = 0 → T = 0) := by
  by_cases h : ∀ T, φ.toPointHom T = 0 → M.red T = 0 → T = 0
  · exact Or.inr h
  push Not at h
  obtain ⟨X, hk, hf, hx⟩ := h
  exact Or.inl (kills_prime_kernel φ hd M.red X hx hk hf)

variable (P : Parameter B n) (v : Values n s)
    (hv : ∀ (M : Good s) (U : M.up), addOrderOf U = n →
      v.atPair M.bar (M.red U) = s.red (P.overQbar M.W U))
    (hc : p.Coprime n)

include hv hc in
theorem dual_frobenius_of_model (M : Good s) (T : M.up) (ht : addOrderOf T = n)
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = p)
    (N : Good s) (e : Isogeny V.toAffine N.W.toAffine) (he : e.degree = 1)
    (X : M.up) (hx : p • X = 0) (hk : φ.toPointHom X ≠ 0)
    (hr : N.red (e.toPointHom (φ.toPointHom X)) = 0) :
    s.F (s.red (P.overQbar V (φ.toPointHom T))) = s.red (P.overQbar M.W T) := by
  have hmul (U : M.up) : φ.dual.toPointHom (φ.toPointHom U) = p • U := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom φ.dual,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom φ, pointMap_dual_pointMap, hd]
  have hd' : φ.dual.degree = p := (degree_dual φ).trans hd
  have hker := kills_prime_kernel φ.dual hd' (N.red.comp e.toPointHom)
    (φ.toPointHom X) hk ((hmul X).trans hx) hr
  have hu : addOrderOf (φ.toPointHom T) = n := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact preserved_order φ (by rwa [hd]) T ht
  have h := frobenius_value_iso P v hv hc N e he _ hu φ.dual hd' hker
  rw [hmul, P.overQbar_generator M.W T ht p hc] at h
  exact h.symm

#print axioms prime_kernel_cases
#print axioms dual_frobenius_of_model

end PrimeTwists.Hecke
