import ECChangeCoords
import PrimeTwists.IsogenyTwoMorphism

/-!
# The two j-invariants of a degree-two isogeny

Translate the nonzero kernel point to the origin and complete the square.
The explicit quotient on this model has the prescribed kernel, so its
target and the given target have the same j-invariant.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {W V : WeierstrassCurve K}

def twoModel (a b : K) : WeierstrassCurve K := ⟨0, a, 0, b, 0⟩

theorem two_coeff (a b : K) : IsogenyTwo.Model (twoModel a b).toAffine a b :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem two_discriminant (a b : K) :
    (twoModel a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [Δ, b₂, b₄, b₆, b₈, twoModel]
  ring

private theorem two_j (a b : K) [(twoModel a b).IsElliptic] :
    (twoModel a b).j = (16 * b ^ 2 * (a ^ 2 - 4 * b))⁻¹ * (16 * (a ^ 2 - 3 * b)) ^ 3 := by
  rw [j_eq, two_discriminant]
  simp only [c₄, b₂, b₄, twoModel]
  ring

variable [CharZero K] [W.IsElliptic] [V.IsElliptic]

theorem sep_zero_char (φ : Isogeny W.toAffine V.toAffine) : Sep φ := by
  refine ((isSeparable_comp_iff φ.dual φ).mp ?_).2
  rw [dual_comp]
  exact (isSeparable_mulByIntIsogeny_iff _ _).mpr (by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr φ.degree_ne_zero)

variable [IsAlgClosed K]

theorem kernel_two (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hk : φ.toPointHom P = 0)
    (Q : W.toAffine.Point) : φ.toPointHom Q = 0 ↔ Q = 0 ∨ Q = P := by
  have hs := sep_zero_char φ
  constructor
  · intro hQ
    by_cases h : Q = 0
    · exact Or.inl h
    have hu := (Nat.card_eq_two_iff' (0 : φ.toPointHom.ker)).mp
      (φ.card_ker_toPointHom_eq_degree.trans hd)
    have he : (⟨Q, hQ⟩ : φ.toPointHom.ker) = ⟨P, hk⟩ :=
      hu.unique (fun e => h (congrArg Subtype.val e)) (fun e => hP (congrArg Subtype.val e))
    exact Or.inr (congrArg Subtype.val he)
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact hk

omit [IsAlgClosed K] [W.IsElliptic] in
theorem normalized_two (P : W.toAffine.Point) (hP : P ≠ 0) (hn : -P = P) :
    (⟨1, P.xCoord, -W.a₁ / 2, P.yCoord⟩ : VariableChange K) • W =
      twoModel (3 * P.xCoord + W.b₂ / 4)
        (3 * P.xCoord ^ 2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2) := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (hP rfl).elim
  rw [Point.neg_some, Point.some.injEq] at hn
  have hy := hn.2
  rw [negY] at hy
  have he := h.1
  rw [equation_iff] at he
  rw [variableChange_def]
  ext <;> simp only [twoModel, Point.xCoord_some, Point.yCoord_some, inv_one,
    Units.val_one, one_pow, one_mul, b₂, b₄]
  · ring
  · ring
  · linear_combination -hy
  · ring
  · linear_combination -he

/- The kernel of the explicit map on the translated model. -/
omit [IsAlgClosed K] [CharZero K] in
theorem explicit_kernel {a b : K} (hb : b ≠ 0)
    (hW : IsogenyTwo.Model W.toAffine a b)
    (hV : IsogenyTwo.Model V.toAffine (-2*a) (a^2 - 4*b))
    (h₀ : W.toAffine.Nonsingular 0 0) (Q : W.toAffine.Point) :
    (IsogenyTwo.quotient hW hV).pointMap Q = 0 ↔ Q = 0 ∨ Q = .some 0 0 h₀ := by
  constructor
  · intro hQ
    rcases Q with _ | ⟨x,y,h⟩
    · exact Or.inl rfl
    by_cases hx : x = 0
    · subst x
      have hy : y^2 = 0 := by simpa using hW.equation_iff.mp h.1
      exact Or.inr ((Point.some.injEq ..).mpr ⟨rfl, sq_eq_zero_iff.mp hy⟩)
    have hq := IsogenyTwo.quotient_some hW hV h hx
    rw [Hom.pointMapHom_apply, hQ] at hq
    exact (Point.some_ne_zero _ hq.symm).elim
  · rintro (rfl | rfl)
    · exact Hom.pointMap_zero _
    · exact IsogenyTwo.quotient_origin hW hV hb h₀

omit [IsAlgClosed K] [CharZero K] in
private theorem same_j (C : VariableChange K) (h : C • W = V) : W.j = V.j := by
  subst V
  exact (variableChange_j _ _).symm

private theorem compare_quotient {a b : K} (hb : b ≠ 0)
    {U : WeierstrassCurve K} [U.IsElliptic] (hW : IsogenyTwo.Model W.toAffine a b)
    (hU : IsogenyTwo.Model U.toAffine (-2*a) (a^2 - 4*b))
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (h₀ : W.toAffine.Nonsingular 0 0) (hk : φ.toPointHom (.some 0 0 h₀) = 0) :
    V.j = U.j := by
  let ψ := Hom.toIsogeny (IsogenyTwo.quotient_ne_zero hW hU)
  have hφ := sep_zero_char φ
  have hψ := sep_zero_char ψ
  have he' : φ.toPointHom.ker = ψ.toPointHom.ker := by
    apply AddSubgroup.ext
    intro Q
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, kernel_two φ hd _ (Point.some_ne_zero _) hk,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    unfold ψ
    rw [Hom.ofIsogeny_toIsogeny, explicit_kernel hb hW hU h₀]
  have he : φ.ker = ψ.ker := by
    rw [ker_eq_map_ker_toPointHom, ker_eq_map_ker_toPointHom, he']
  obtain ⟨C, ⟨hc, _⟩, _⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    φ.card_ker_eq_degree ψ.card_ker_eq_degree he
  exact same_j C hc

private theorem normalized_formula (a b : K) [(twoModel a b).IsElliptic]
    (φ : Isogeny (twoModel a b).toAffine V.toAffine) (hd : φ.degree = 2)
    (h₀ : (twoModel a b).toAffine.Nonsingular 0 0)
    (hk : φ.toPointHom (.some 0 0 h₀) = 0) :
    let t := 16 * (a^2 - 4*b) / b
    b ≠ 0 ∧ t ≠ 0 ∧ (twoModel a b).j * t = (t+16)^3 ∧ V.j * t^2 = (t+256)^3 := by
  have hδ := ((twoModel a b).isUnit_Δ).ne_zero
  rw [two_discriminant] at hδ
  have hb : b ≠ 0 := fun e => hδ (by rw [e]; ring)
  have hD : a^2 - 4*b ≠ 0 := fun e => hδ (by rw [e, mul_zero])
  have hD' : (-2*a)^2 - 4*(a^2 - 4*b) = 16*b := by ring
  have hu : (twoModel (-2*a) (a^2 - 4*b)).IsElliptic := by
    rw [isElliptic_iff, two_discriminant, hD']
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hD))
      (mul_ne_zero (by norm_num) hb))
  have hj : V.j = (twoModel (-2*a) (a^2 - 4*b)).j :=
    compare_quotient hb (two_coeff a b) (two_coeff _ _) φ hd h₀ hk
  dsimp only
  refine ⟨hb, div_ne_zero (mul_ne_zero (by norm_num) hD) hb, ?_, ?_⟩
  · rw [two_j, mul_assoc]
    apply mul_left_cancel₀ hδ
    rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
    field_simp
    ring
  · rw [hj, two_j, hD']
    field_simp
    ring

/-- The two projections to the j-line at a given nonzero point of the
degree-two kernel, with the parameter read off from the source equation. -/
theorem two_formula (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hk : φ.toPointHom P = 0) :
    let a := 3 * P.xCoord + W.b₂ / 4
    let b := 3 * P.xCoord ^ 2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2
    let t := 16 * (a^2 - 4*b) / b
    b ≠ 0 ∧ t ≠ 0 ∧ W.j * t = (t+16)^3 ∧ V.j * t^2 = (t+256)^3 := by
  intro a b t
  have hn : -P = P :=
    ((kernel_two φ hd P hP hk (-P)).mp (by rw [map_neg, hk, neg_zero])).resolve_left
      (neg_ne_zero.mpr hP)
  let C : VariableChange K := ⟨1, P.xCoord, -W.a₁ / 2, P.yCoord⟩
  have hC : C • W = twoModel a b := normalized_two P hP hn
  have hu : (twoModel a b).IsElliptic := by rw [← hC]; infer_instance
  have hi : C⁻¹ • twoModel a b = W := by rw [← hC, inv_smul_smul]
  have h₀ : (twoModel a b).toAffine.Nonsingular 0 0 := by
    rw [← equation_iff_nonsingular, (two_coeff a b).equation_iff]
    ring
  let d := variableChangeIsogeny C⁻¹ hi
  have hQ : d.toPointHom (.some 0 0 h₀) = P := by
    apply (changed_iff C⁻¹ hi _ (Point.some_ne_zero _) P hP).mp
    rw [Changed, VariableChange.inv_def]
    simp only [C, inv_one, Units.val_one, one_pow, Point.xCoord_some, Point.yCoord_some]
    constructor <;> ring
  have hψ : (φ.comp d).degree = 2 := by
    rw [degree_comp, hd, show d.degree = 1 from degree_variableChangeIsogeny _ _, mul_one]
  have hφ := sep_zero_char φ
  have hds := sep_zero_char d
  have hcomp := sep_zero_char (φ.comp d)
  have hk' : (φ.comp d).toPointHom (.some 0 0 h₀) = 0 := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
      Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom,
      Hom.pointMap_ofIsogeny_eq_toPointHom, hQ, hk]
  rw [same_j C hC]
  exact normalized_formula a b _ hψ h₀ hk'

#print axioms two_formula

end PrimeTwists.Elliptic.Specialize
