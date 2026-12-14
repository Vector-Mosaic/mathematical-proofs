import HEtaleProduct
import HEtaleModel

/-!
# Quotients by an étale kernel

If reduction is injective on the kernel of an odd-degree isogeny, a single
target model of good reduction carries the entire formal subgroup into
the formal subgroup. The kernel product fixes the scale of the abscissa.
Changing the two-torsion point used to fix this scale changes it by a unit.
-/

noncomputable section
namespace PrimeTwists.Hecke

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open Elliptic.Specialize Descent.Quotient
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

private theorem common_scale (s : Fibre B p) (x c : Fin 3 → Tate.K)
    (h : ∀ i j, i ≠ j → s.v (c i * (x j - x i)) = 1) :
    ∀ i j, i ≠ j → s.v (c 0 * (x i - x j)) = 1 := by
  have hc (j : Fin 3) : s.v (c 0) = s.v (c j) := by
    by_cases he : j = 0
    · rw [he]
    have h₁ := h 0 j (Ne.symm he)
    have h₂ := h j 0 he
    rw [map_mul] at h₁
    rw [map_mul, ← neg_sub (x j) (x 0), Valuation.map_neg] at h₂
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₁) (h₁.trans h₂.symm)
  intro i j hij
  rw [map_mul, hc j, ← map_mul, h j i hij.symm]

/-- A target equation of good reduction preserving the formal subgroup
whenever the given isogeny has injective reduction on its geometric kernel. -/
theorem etale_quotient_of_odd (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny M.W.toAffine V.toAffine) (ho : Odd φ.degree)
    (hk : ∀ X, φ.toPointHom X = 0 → M.red X = 0 → X = 0) :
    ∃ (N : Good s) (e : Isogeny V.toAffine N.W.toAffine), e.degree = 1 ∧
      ∀ X, M.red X = 0 → N.red (e.toPointHom (φ.toPointHom X)) = 0 := by
  obtain ⟨U,hn,ht,hi⟩ := marks M
  choose c hc hu hp using fun i ↦ Etale.scalar_of_odd M φ ho hk (U i) (hn i) (ht i)
  let x := fun i ↦ (φ.toPointHom (U i)).xCoord
  have hunit := common_scale s x c (fun i j hij ↦ hu i (U j) (hn j) (ht j)
    (fun he ↦ hij (hi (congrArg Point.xCoord he.symm))))
  obtain ⟨W,hW,e,h₁,h₃,he,h⟩ := Etale.change V (c 0) (x 0) (hc 0)
  let P := fun i ↦ e.toPointHom (φ.toPointHom (U i))
  have hP (i : Fin 3) : P i ≠ 0 ∧ (P i).xCoord = c 0 * (x i - x 0) :=
    h _ (Etale.mark_ne_of_odd M φ ho (U i) (hn i) (ht i))
  have ht' (i : Fin 3) : P i + P i = 0 := by
    unfold P
    rw [← map_add, ← map_add, ht, map_zero, map_zero]
  have hi' (i : Fin 3) : s.v (P i).xCoord ≤ 1 := by
    rw [(hP i).2]
    by_cases h0 : i = 0
    · rw [h0, sub_self, mul_zero, map_zero]
      exact zero_le
    exact (hunit i 0 h0).le
  have hu' (i j : Fin 3) (hij : i ≠ j) : s.v ((P i).xCoord - (P j).xCoord) = 1 := by
    rw [(hP i).2, (hP j).2, ← mul_sub, sub_sub_sub_cancel_right]
    exact hunit i j hij
  obtain ⟨hI,hS⟩ := Etale.good s W h₁ h₃ P (fun i ↦ (hP i).1) ht' hi' hu'
  let N : Good s := { W := W }
  refine ⟨N,e,he,?_⟩
  intro X hX
  by_cases hx : X = 0
  · rw [hx, map_zero, map_zero, map_zero]
  have hn' : φ.toPointHom X ≠ 0 := fun hz ↦ hx (hk X hz hX)
  apply (Point.reductionHom_eq_zero_iff s.v (W := W.toAffine) _).mpr
  right
  rw [(h _ hn').2]
  exact hp 0 X hx hX

/-- The residue-prime case of the odd-degree quotient construction. -/
theorem etale_quotient (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = p)
    (hk : ∀ X, φ.toPointHom X = 0 → M.red X = 0 → X = 0) :
    ∃ (N : Good s) (e : Isogeny V.toAffine N.W.toAffine), e.degree = 1 ∧
      ∀ X, M.red X = 0 → N.red (e.toPointHom (φ.toPointHom X)) = 0 :=
  etale_quotient_of_odd M φ (hd.symm ▸ (Fact.out : p.Prime).odd_of_ne_two s.odd) hk

#print axioms etale_quotient_of_odd
#print axioms etale_quotient
end PrimeTwists.Hecke
