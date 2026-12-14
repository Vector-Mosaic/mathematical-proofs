import ECValues
import SplitIdeal

/-!
# The class action at a split prime from the two ideal isogenies

For the convention ℂ/𝔞 the inclusion 𝔭𝔞 ⊆ 𝔞 goes from the translated
pair to the original one. Choose the prime 𝔭 not in the kernel of the
CM type on the tangent line. Multiplication by a suitable element factors
through the inclusion and has nonzero differential. Hence the inclusion
is separable, and its dual acts as Frobenius up to an isomorphism.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve NumberField nonZeroDivisors

variable {B : ShortCurve} {p n : ℕ} [Fact p.Prime] {s : Fibre B p}
    {F : Domain} {ρ : 𝓞 F.K →+* s.field}

structure AtSplit (v : Values n s) (F : Domain) (ρ : 𝓞 F.K →+* s.field)
    (Y : F.Pic → s.points) where
  W : F.Pic → WeierstrassCurve s.field
  [ell : ∀ i, (W i).IsElliptic]
  T : ∀ i, (W i).toAffine.Point
  ht : ∀ i, addOrderOf (T i) = n
  action : ∀ i, 𝓞 F.K →+* Endo (W i)
  mult : ∀ i z, tangent (W i) (action i z) = ρ z
  point : ∀ i, v.atPair (W i) (T i) = Y i
  inclusion : ∀ (P : F.A), Ideal.absNorm P.val = p → ∀ i j : F.Pic,
    j = ClassGroup.mk0 P * i →
    ∃ μ : Isogeny (W j).toAffine (W i).toAffine, μ.degree = p ∧
      (∃ k : ℕ, k.Coprime n ∧ (Hom.ofIsogeny μ).pointMap (T j) = k • T i) ∧
      ∀ z ∈ P.val, z ≠ 0 → ∃ ν : Isogeny (W i).toAffine (W j).toAffine,
        action j z = Hom.ofIsogeny (ν.comp μ)

attribute [instance] AtSplit.ell

theorem separable {k : Type} [Field k] {W V : WeierstrassCurve k}
    [W.IsElliptic] [V.IsElliptic] {μ : Isogeny W.toAffine V.toAffine}
    {ν : Isogeny V.toAffine W.toAffine} (h : tangent W (Hom.ofIsogeny (ν.comp μ)) ≠ 0) :
    Algebra.IsSeparable μ.fieldPullback.fieldRange W.toAffine.FunctionField := by
  refine ((isSeparable_comp_iff ν μ).mp ?_).2
  apply (isSeparable_iff_pullbackDifferential_ne_zero _).mpr
  rw [← Hom.pullbackDifferential_ofIsogeny, tangent_spec W]
  exact smul_ne_zero h (invariantDifferential_ne_zero _)

/-- A single ideal works on the whole packet, including every image. -/
theorem AtSplit.permutation {v : Values n s} {Y : F.Pic → s.points}
    (R : AtSplit v F ρ Y) (hc : p.Coprime n) (hp : 3 < p)
    (hs : kroneckerSym (NumberField.discr F.K) p = 1) :
    ∃ P : F.A, Ideal.absNorm P.val = p ∧ ∀ i, s.F (Y i) = Y (ClassGroup.mk0 P * i) := by
  obtain ⟨P,hP,z,hz,hρ⟩ := split_ideal hp hs ρ
  have hz' : z ≠ 0 := fun h => hρ (h ▸ map_zero ρ)
  refine ⟨P,hP,fun i => ?_⟩
  obtain ⟨μ,hm,hl,hfac⟩ := R.inclusion P hP i _ rfl
  obtain ⟨ν,he⟩ := hfac z hz hz'
  have hsep := separable (μ := μ) (ν := ν) (by rw [← he, R.mult]; exact hρ)
  rw [← R.point, ← R.point (ClassGroup.mk0 P * i)]
  exact v.split hc _ (R.ht _) _ (R.ht _) μ hm hsep hl

#print axioms separable
#print axioms AtSplit.permutation
end PrimeTwists.Elliptic
