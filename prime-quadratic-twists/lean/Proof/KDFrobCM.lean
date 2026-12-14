import ECGoodOrbit
import ECInertSS

/-!
# Conjugate CM models at inert primes

Transport the labelled action through the chosen field automorphism before
specializing. Its reduction makes the special fibre supersingular, hence
every point killed by the residue characteristic specializes to zero.
-/

noncomputable section
namespace PrimeTwists.Descent

open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]
    {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

theorem cm_inert_model (s : Fibre B p) (hp : 3 < p)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (hi : legendreSym p (NumberField.discr F.K) = -1) (i : F.Pic) (g : GQ) :
    ∃ M : Good s, ∃ e : Isogeny ((D.W i).map g.toRingHom).toAffine M.W.toAffine,
      e.degree = 1 ∧ ∀ Q : ((D.W i).map g.toRingHom).toAffine.Point,
        p • Q = 0 → M.red (e.toPointHom Q) = 0 := by
  let D' : Family Tate.K F (cmType (g.toAlgHom.comp τ)) := D.base g.toRingHom
  obtain ⟨A, hA⟩ := integral_family s hp D' hs
  obtain ⟨e, he, _⟩ := hA i
  refine ⟨A.model i, e, he, ?_⟩
  change ∀ Q : (D'.W i).toAffine.Point, p • Q = 0 → (A.model i).red (e.toPointHom Q) = 0
  intro Q hQ
  have hss := inert_ss ((A.fibre hp).action i) hs.2.1 hi
  by_contra hne
  have hz : p • (A.model i).red (e.toPointHom Q) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hQ, map_zero, map_zero]
  exact prime_ne_char hss _ (addOrderOf_eq_prime hz hne)

#print axioms cm_inert_model

end PrimeTwists.Descent
