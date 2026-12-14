import ECReductions
import ECCompose
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability

/-!
# Separable isogenies and geometric kernels

A prime-to-characteristic degree gives separability by comparison with
multiplication by the degree. Over an algebraically closed field, a
separable isogeny has as many kernel points as its degree. We apply
Cauchy's theorem to this kernel and the isogeny factorization theorem
to inclusions of such kernels.
-/

namespace PrimeTwists.Elliptic
open TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

abbrev Sep (φ : Isogeny W.toAffine V.toAffine) :=
  Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField

theorem sep_degree {p : ℕ} [Fact p.Prime] [CharP K p]
    (φ : Isogeny W.toAffine V.toAffine) (hc : p.Coprime φ.degree) : Sep φ := by
  have hp : p.Prime := Fact.out
  have h : (φ.degree : K) ≠ 0 :=
    fun hz => hp.coprime_iff_not_dvd.mp hc ((CharP.cast_eq_zero_iff K p _).mp hz)
  refine ((isSeparable_comp_iff φ.dual φ).mp ?_).2
  rw [dual_comp]
  exact (isSeparable_mulByIntIsogeny_iff _ _).mpr (by rwa [Int.cast_natCast])

variable [IsAlgClosed K]

theorem ker_prime (φ : Isogeny W.toAffine V.toAffine) (hs : Sep φ) (hd : φ.degree ≠ 1) :
    ∃ (r : ℕ) (_ : r.Prime) (T : W.toAffine.Point), addOrderOf T = r ∧
      (Hom.ofIsogeny φ).pointMap T = 0 := by
  obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd hd
  let _ : Fact r.Prime := ⟨hr⟩
  have hcard : r ∣ Nat.card φ.toPointHom.ker := by
    rw [φ.card_ker_toPointHom_eq_degree]
    exact hdiv
  obtain ⟨T, hT⟩ := exists_prime_addOrderOf_dvd_card' r hcard
  refine ⟨r, hr, T.val, ?_, ?_⟩
  · exact (addOrderOf_injective φ.toPointHom.ker.subtype Subtype.val_injective T).trans hT
  · rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact T.property

theorem sep_factor {U : WeierstrassCurve K} [U.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (d : Isogeny W.toAffine U.toAffine)
    (hφ : Sep φ) (hd : Sep d)
    (hk : ∀ T, (Hom.ofIsogeny d).pointMap T = 0 → (Hom.ofIsogeny φ).pointMap T = 0) :
    ∃ e : Isogeny U.toAffine V.toAffine, e.comp d = φ ∧ Sep e := by
  have hker : d.ker ≤ φ.ker := by
    intro Q hQ
    obtain ⟨T, rfl⟩ := (Point.equivBaseChangeSelf W.toAffine).surjective Q
    rw [mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom] at hQ ⊢
    exact hk T hQ
  obtain ⟨e, he, -⟩ := (existsUnique_comp_eq_iff_ker_le d.card_ker_eq_degree φ).mpr hker
  refine ⟨e, he, ((isSeparable_comp_iff e d).mp ?_).1⟩
  rw [he]
  exact hφ

#print axioms sep_degree
#print axioms ker_prime
#print axioms sep_factor

end PrimeTwists.Elliptic
