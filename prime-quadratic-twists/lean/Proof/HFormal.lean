import KDQuotGood

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace PrimeTwists.Hecke

open Elliptic.Specialize

/-- The good model of the quotient by a kernel reducing to zero carries the
whole kernel of reduction to zero. Translate by a lifted two-torsion point:
the two translated images have the same abscissa, and negation fixes the
image of the two-torsion point. -/
theorem formal_quotient {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
    (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = p)
    (hk : ∀ T, φ.toPointHom T = 0 → M.red T = 0) :
    ∃ (N : Good s) (e : Isogeny V.toAffine N.W.toAffine),
      e.degree = 1 ∧ ∀ X, M.red X = 0 → N.red (e.toPointHom (φ.toPointHom X)) = 0 := by
  obtain ⟨N, e, he, _, hr⟩ := Descent.Quotient.good M φ hd hk
  obtain ⟨U, hn, ht, _⟩ := Descent.Quotient.marks M
  let f := N.red.comp (e.toPointHom.comp φ.toPointHom)
  refine ⟨N, e, he, fun X hX => ?_⟩
  have hsum : M.red (U 0 + X) = M.red (U 0) := by rw [map_add, hX, add_zero]
  have hP : f (U 0) ≠ 0 ∧ (f (U 0)).xCoord = (M.red (U 0)).xCoord ^ p :=
    hr (U 0) (hn 0)
  have hQ : f (U 0 + X) ≠ 0 ∧ (f (U 0 + X)).xCoord = (M.red (U 0)).xCoord ^ p := by
    rw [← hsum]
    exact hr (U 0 + X) (hsum.trans_ne (hn 0))
  have hneg : -f (U 0) = f (U 0) :=
    neg_eq_of_add_eq_zero_left (by rw [← map_add, ht 0, map_zero])
  have heq : f (U 0 + X) = f (U 0) :=
    (Point.eq_or_eq_neg_of_xCoord_eq hQ.1 hP.1 (hQ.2.trans hP.2.symm)).elim
      id (fun h => h.trans hneg)
  rw [map_add] at heq
  exact add_left_cancel (heq.trans (add_zero _).symm)

#print axioms formal_quotient

end PrimeTwists.Hecke
