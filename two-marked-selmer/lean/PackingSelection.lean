import PackingChord
import WitnessMarked
import KernelRankHeight
import RepulsionChord
import DivisionHeightPoint

/-! # Choosing a projected mark from the actual witnesses

The split witness excludes doubles and repeated roots. The irreducible
witness excludes rational 2-torsion. Together these show that each mark
has infinite order. An explicit variable change carries the chord relation
to the same short model used in the point count. -/

noncomputable section
namespace TwoMarked.Packing
open WeierstrassCurve Repulsion Division
open scoped RealInnerProductSpace

private theorem no_torsion_of_no_double {G : Type*} [AddCommGroup G]
    (h₂ : ∀ P : G, P+P = 0 → P = 0) (P : G) (hd : ¬ ∃ Q, Q+Q=P) :
    ¬ IsOfFinAddOrder P := by
  intro h
  have hu := addOrderOf_nsmul_eq_zero P
  have hp := h.addOrderOf_pos
  rcases Nat.even_or_odd (addOrderOf P) with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [hm, add_smul] at hu
    have := Nat.le_of_dvd (show 0 < m by omega)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h₂ _ hu))
    omega
  · rw [hm, add_smul, one_smul, two_mul, add_smul] at hu
    exact hd ⟨-(m • P), by rw [← neg_add, neg_eq_iff_add_eq_zero]; exact hu⟩

theorem model_eq (x : Label) : (model x)⁄ℚ =
    change ℚ x • curve (coeff x).1 (coeff x).2 := by
  rw [← change_eq ℚ x]
  simp [curve, Division.short, Component.short, baseChange, WeierstrassCurve.map]

private def eqPoints {W V : WeierstrassCurve ℚ} (h : W = V) :
    W.toAffine.Point ≃+ V.toAffine.Point := by
  subst V
  exact AddEquiv.refl _

private lemma eqPoints_some {W V : WeierstrassCurve ℚ} (h : W = V) {a b : ℚ}
    (ha : W.toAffine.Nonsingular a b) :
    eqPoints h (.some _ _ ha) = .some a b (h ▸ ha) := by
  subst V
  rfl

/-- The actual affine transformation from the original to the short equation. -/
def toShort (x : Label) (A B : ℤ) (he : coeff x = (A,B)) :
    ((model x)⁄ℚ).toAffine.Point ≃+ Points A B :=
  (eqPoints (show (model x)⁄ℚ = change ℚ x • curve A B from by
    rw [model_eq, he])).trans (Affine.Point.addEquivVariableChange _ _)

theorem toShort_mark {x : Label} {A B : ℤ} (he : coeff x = (A,B))
    (hd : (Component.short A B).Δ ≠ 0) (i : Fin 3)
    (h : ((model x)⁄ℚ).toAffine.Nonsingular (root x i) 0) :
    toShort x A B he (.some _ _ h) = point A B (mark x i) := by
  have ho : OnCurve A B (mark x i) := by
    simpa only [he, OnCurve] using mark_equation x i
  rw [toShort, AddEquiv.trans_apply, eqPoints_some, ho.point_eq hd]
  change Affine.Point.equivVariableChange _ _ _ = _
  rw [Affine.Point.equivVariableChange_some, Affine.Point.some.injEq, mark_eq]
  simp only [change, markedPoint, Units.val_mk0]
  push_cast
  constructor
  <;> ring

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {x : Label} {A B : ℤ}

attribute [local instance high] Witness.instDecidableEqRat_witnessMarked in
private theorem cannot_double (hp : 101 ≤ p) (hs : Frequency.residue p x ∈ Witness.splitGood p)
    (i : Fin 3) (hm : ((model x)⁄ℚ).toAffine.Nonsingular (root x i) 0) :
    ¬ ∃ Q, Q+Q = Affine.Point.some _ _ hm := by
  classical
  rintro ⟨Q,hQ⟩
  apply Witness.noDouble_mark hp hs (mark_mem x i) hm
  let f := ((model x)⁄ℚ).toAffine.pointMap ℚ_[p]
  exact ⟨f Q, by rw [← map_add, hQ]⟩

theorem witness_nontorsion (hp : 101 ≤ p) (hq : 101 ≤ q)
    (hs : Frequency.residue p x ∈ Witness.splitGood p)
    (hr : Frequency.residue q x ∈ Witness.irredGood q)
    (he : coeff x = (A,B)) (hd : (Component.short A B).Δ ≠ 0) (i : Fin 3) :
    ¬ IsOfFinAddOrder (point A B (mark x i)) := by
  classical
  have hm := Witness.mark_ns hp hs (mark_mem x i)
  let P : ((model x)⁄ℚ).toAffine.Point := .some _ _ hm
  have ht : ¬ IsOfFinAddOrder P := by
    apply no_torsion_of_no_double (Witness.noTwo hq hr)
    have h := cannot_double hp hs i hm
    rwa [Subsingleton.elim Witness.instDecidableEqRat_witnessMarked
      (inferInstance : DecidableEq ℚ)] at h
  intro h
  obtain ⟨m,hm',hm₀⟩ := h.exists_nsmul_eq_zero
  rw [← toShort_mark he hd i hm, ← map_nsmul, map_eq_zero_iff _ (toShort x A B he).injective] at hm₀
  apply ht
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm',hm₀⟩

theorem witness_sum (hp : 101 ≤ p) (hs : Frequency.residue p x ∈ Witness.splitGood p)
    (he : coeff x = (A,B)) (hd : (Component.short A B).Δ ≠ 0) :
    point A B (mark x 0) + point A B (mark x 1) + point A B (mark x 2) = 0 := by
  have hm (i : Fin 3) := Witness.mark_ns hp hs (mark_mem x i)
  have hne : x.2.2.1 ≠ x.2.2.2 := fun h => Witness.noRepeated hp hs (.inl h)
  rw [← toShort_mark he hd 0 (hm 0), ← toShort_mark he hd 1 (hm 1),
    ← toShort_mark he hd 2 (hm 2), ← map_add, ← map_add]
  have hsum := Witness.mark_sum hne (hm 0) (hm 1) (hm 2)
  rw [Subsingleton.elim Witness.instDecidableEqRat_witnessMarked
    (inferInstance : DecidableEq ℚ)] at hsum
  have hsum' : Affine.Point.some _ _ (hm 0) + Affine.Point.some _ _ (hm 1) =
      -Affine.Point.some _ _ (hm 2) := hsum
  rw [hsum', neg_add_cancel, map_zero]

/-- The comparison is expressed on any specified short equation with these
coefficients, so equality of the retained mark really fixes the axis. -/
def Selected (x : Label) (i : Fin 2) (j : Fin 3) : Prop :=
  i.castSucc ≠ j ∧ (mark x i.castSucc).1 ≠ (mark x j).1 ∧
  ∀ (A B : ℤ), coeff x = (A,B) → ∀ [_hE : (curve A B).IsElliptic],
    ‖heightDirection (curve A B) (point A B (mark x i.castSucc))‖ = 1 ∧
    1/2 ≤ ⟪heightDirection (curve A B) (point A B (mark x j)),
      -heightDirection (curve A B) (point A B (mark x i.castSucc))⟫

theorem witness_select (hp : 101 ≤ p) (hq : 101 ≤ q)
    (hs : Frequency.residue p x ∈ Witness.splitGood p)
    (hr : Frequency.residue q x ∈ Witness.irredGood q) :
    ∃ i j, Selected x i j := by
  let A := (coeff x).1
  let B := (coeff x).2
  have he : coeff x = (A,B) := rfl
  have hd : (Component.short A B).Δ ≠ 0 := by
    have hΔ : (model x).Δ ≠ 0 := fun h =>
      Witness.good_reduction hp (Or.inl hs) (by rw [h]; exact dvd_zero _)
    change (Division.short x).Δ ≠ 0
    rw [short_discriminant]
    exact mul_ne_zero (by decide) hΔ
  let hE := curve_elliptic hd
  have ht := witness_nontorsion hp hq hs hr he hd
  have choose (i : Fin 2) (j : Fin 3) (hij : i.castSucc ≠ j)
      (h : 1/2 ≤ ⟪heightDirection (curve A B) (point A B (mark x j)),
        -heightDirection (curve A B) (point A B (mark x i.castSucc))⟫) : Selected x i j := by
    refine ⟨hij, mark_distinct (Witness.noRepeated hp hs) hij, ?_⟩
    intro a b hab _
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (he.symm.trans hab)
    exact ⟨heightDirection_unit _ (ht _), h⟩
  rcases heightDirection_choose _ (ht 0) (ht 1) (ht 2) (witness_sum hp hs he hd)
      with h|h|h
  · exact ⟨0,1,choose 0 1 (by decide) h⟩
  · exact ⟨0,2,choose 0 2 (by decide) h⟩
  · exact ⟨1,2,choose 1 2 (by decide) h⟩

#print axioms witness_select

end TwoMarked.Packing
