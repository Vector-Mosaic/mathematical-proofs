import HDualBase
import HFormal
import HEtale

/-!
# The reverse Frobenius relation

Both possible reduction behaviours of the kernel admit a good quotient
model preserving formal points. In the direction detected by a surviving
formal p-torsion point, the dual kernel therefore reduces to zero.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Descent Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {V : WeierstrassCurve Tate.K} [V.IsElliptic]

theorem quotient_preserves_reduction (M : Good s)
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = p) :
    ∃ (N : Good s) (e : Isogeny V.toAffine N.W.toAffine),
      e.degree = 1 ∧ ∀ X, M.red X = 0 → N.red (e.toPointHom (φ.toPointHom X)) = 0 := by
  rcases prime_kernel_cases M φ hd with hk | hk
  · exact formal_quotient M φ hd hk
  · exact etale_quotient M φ hd hk

theorem dual_frobenius_value (P : Parameter B n) (v : Values n s)
    (hv : ∀ (M : Good s) (U : M.up), addOrderOf U = n →
      v.atPair M.bar (M.red U) = s.red (P.overQbar M.W U))
    (hc : p.Coprime n) (M : Good s) (T : M.up) (ht : addOrderOf T = n)
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = p)
    (hx : ∃ X : M.up, X ≠ 0 ∧ p • X = 0 ∧ M.red X = 0 ∧ φ.toPointHom X ≠ 0) :
    s.F (s.red (P.overQbar V (φ.toPointHom T))) = s.red (P.overQbar M.W T) := by
  obtain ⟨X, _, hx, hr, hk⟩ := hx
  obtain ⟨N, e, he, hf⟩ := quotient_preserves_reduction M φ hd
  exact dual_frobenius_of_model P v hv hc M T ht φ hd N e he X hx hk (hf X hr)

#print axioms quotient_preserves_reduction
#print axioms dual_frobenius_value

end PrimeTwists.Hecke
