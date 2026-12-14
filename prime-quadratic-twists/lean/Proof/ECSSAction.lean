import ECReductions
import ECInertSS
import ECSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability

/-!
# Noncommuting endomorphisms at an inert CM prime

Take relative Frobenius followed by a separable isogeny from the twist
back to the original curve. An endomorphism commuting with this composite
has Frobenius-fixed tangent multiplier. The CM square root of the
discriminant has the opposite multiplier under Frobenius.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve

/-- Any two supersingular curves are connected by a separable isogeny. -/
def ConnectedSS (K : Type) [Field K] (p : ℕ) : Prop :=
  ∀ (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic],
    W.IsSupersingular p → V.IsSupersingular p →
      ∃ φ : Isogeny W.toAffine V.toAffine, Sep φ

variable {K : Type} [Field K] {W : WeierstrassCurve K} [W.IsElliptic]
    {F : Domain} {p : ℕ} [hp' : Fact p.Prime] [CharP K p]

private theorem inert_root {d : ℤ} (hp : 3 < p) (hi : legendreSym p d = -1)
    (x : K) (hx : x ^ 2 = (d : K)) : frobenius K p x ≠ x := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hd : (d : K) ^ (p / 2) = -1 := by
    have h := congrArg (algebraMap (ZMod p) K) (legendreSym.eq_pow p d)
    rw [hi, map_intCast, map_pow, map_intCast, Int.cast_neg, Int.cast_one] at h
    exact h.symm
  have hx₀ : x ≠ 0 := by
    intro h
    rw [← hx, h, zero_pow (by decide : 2 ≠ 0), zero_pow (by omega : p / 2 ≠ 0)] at hd
    exact neg_ne_zero.mpr one_ne_zero hd.symm
  have htwo : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := K) (n := 2)]
    exact fun h => (not_le.mpr (by omega : 2 < p))
      (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp h))
  have hodd := hp'.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hf : frobenius K p x = -x := by
    rw [frobenius_def]
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by congr 1; omega
      _ = -x := by rw [pow_succ, pow_mul, hx, hd, neg_one_mul]
  intro he
  exact mul_ne_zero htwo hx₀ (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (he.symm.trans hf))

private theorem fixed_multiplier
    (φ : Isogeny (W.map (frobenius K p)).toAffine W.toAffine) (hs : Sep φ)
    (u : Isogeny W.toAffine W.toAffine)
    (he : (Hom.ofIsogeny u) * Hom.ofIsogeny (φ.comp (relativeFrobeniusIsogeny p W.toAffine)) =
      Hom.ofIsogeny (φ.comp (relativeFrobeniusIsogeny p W.toAffine)) * Hom.ofIsogeny u) :
    frobenius K p (tangent W (Hom.ofIsogeny u)) = tangent W (Hom.ofIsogeny u) := by
  rw [Hom.mul_def, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny] at he
  have h := Hom.ofIsogeny_injective he
  rw [Isogeny.comp_assoc φ, relativeFrobeniusIsogeny_comp,
    ← Isogeny.comp_assoc, ← Isogeny.comp_assoc, Isogeny.comp_right_inj] at h
  have hu := tangent_spec W (Hom.ofIsogeny u)
  rw [Hom.pullbackDifferential_ofIsogeny] at hu
  have hv := u.map_pullbackDifferential_invariantDifferential_eq_smul (frobenius K p) hu
  obtain ⟨c, hc⟩ := φ.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
  have hφ := (isSeparable_iff_pullbackDifferential_ne_zero φ).mp hs
  apply smul_left_injective K hφ
  calc
    _ = (φ.comp (u.map (frobenius K p))).pullbackDifferential (invariantDifferential W.toAffine) := by
      rw [Isogeny.pullbackDifferential_comp, LinearMap.comp_apply, hc, map_smul, hv, smul_comm]
    _ = _ := by rw [← h, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply, hu, map_smul]

theorem inert_noncomm [IsAlgClosed K] (a : 𝓞 F.K →+* Endo W) (hp : 3 < p)
    (hΔ : NumberField.discr F.K ≡ 1 [ZMOD 8])
    (hi : legendreSym p (NumberField.discr F.K) = -1) (h : ConnectedSS K p) :
    ∃ x y : Endo W, x * y ≠ y * x := by
  have hss := inert_ss a hΔ hi
  have htw : (W.map (frobenius K p)).IsSupersingular p :=
    (@WeierstrassCurve.isSupersingular_baseChange_iff K _ p W _ K _
      (frobenius K p).toAlgebra).mpr hss
  obtain ⟨φ, hφ⟩ := h _ W htw hss
  let z := a (2 * F.theta - 1)
  have hz : (tangent W z) ^ 2 = ((NumberField.discr F.K : ℤ) : K) := by
    have hd : 1 - 4 * F.c = NumberField.discr F.K := by
      have := hΔ.eq
      unfold Domain.c
      omega
    rw [show z = _ from rfl, ← map_pow, ← map_pow, F.theta_relation, hd, map_intCast, map_intCast]
  have hn := inert_root hp hi _ hz
  obtain ⟨u, hu⟩ := z.eq_zero_or_exists_ofIsogeny.resolve_left (by
    intro hzero
    exact hn (by rw [hzero, map_zero, map_zero]))
  rw [hu] at hn
  exact ⟨Hom.ofIsogeny u, Hom.ofIsogeny (φ.comp (relativeFrobeniusIsogeny p W.toAffine)),
    fun he => hn (fixed_multiplier φ hφ u he)⟩

#print axioms inert_noncomm
end PrimeTwists.Elliptic
