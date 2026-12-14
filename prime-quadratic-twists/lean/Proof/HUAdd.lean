import HUPoint

/-!
# Evaluating the group law

The ultrafilter decides the equalities in the formula for the slope, and
evaluation commutes with pointwise division, including at zero. Transfer
the affine addition formula when both summands and the sum are nonzero.
The origin flag and comparison with the negative handle the other cases.
-/

noncomputable section
namespace PrimeTwists.Hecke.Eval

open Filter WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {L : Eval} {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}

theorem ne (L : Eval) (a b : ℕ → Tate.K) :
    L.e a ≠ L.e b ↔ ∀ᶠ i in Ω, a i ≠ b i := by
  rw [Ne, L.eq, ← Ultrafilter.eventually_not]

/-- Inversion commutes with evaluation even for sequences with some zero terms. -/
theorem inv (L : Eval) (a : ℕ → Tate.K) :
    L.e (fun i => (a i)⁻¹) = (L.e a)⁻¹ := by
  by_cases ha : L.e a = 0
  · rw [ha, inv_zero, L.vanishes]
    filter_upwards [(L.vanishes _).mp ha] with i hi
    rw [hi, inv_zero]
  · have h : ∀ᶠ i in Ω, a i ≠ 0 := Ultrafilter.eventually_not.mpr
      (fun he ↦ ha ((L.vanishes _).mpr he))
    apply mul_right_cancel₀ ha
    rw [inv_mul_cancel₀ ha, ← map_mul, ← map_one L.e, L.eq]
    filter_upwards [h] with i hi
    exact inv_mul_cancel₀ hi

theorem div (L : Eval) (a b : ℕ → Tate.K) :
    L.e (fun i => a i / b i) = L.e a / L.e b := by
  simp only [div_eq_mul_inv]
  exact (map_mul L.e a (fun i => (b i)⁻¹)).trans (congrArg (L.e a * ·) (L.inv b))

/-- An equality test on two sequences selects the branch seen by evaluation. -/
theorem ite_eq (L : Eval) (x y a b : ℕ → Tate.K) :
    L.e (fun i => if x i = y i then a i else b i) =
      if L.e x = L.e y then L.e a else L.e b := by
  split_ifs with h
  · apply (L.eq _ _).mpr
    filter_upwards [(L.eq x y).mp h] with i hi
    exact ite_eq_left hi
  · apply (L.eq _ _).mpr
    filter_upwards [(L.ne x y).mp h] with i hi
    exact ite_eq_right hi

private theorem eval_negY (L : Eval) (W : ℕ → WeierstrassCurve Tate.K)
    (x y : ℕ → Tate.K) :
    L.e (fun i => (W i).toAffine.negY (x i) (y i)) =
      (L.curve W).toAffine.negY (L.e x) (L.e y) := by
  change L.e (-y - (fun i => (W i).a₁) * x - (fun i => (W i).a₃)) = _
  rw [map_sub, map_sub, map_mul, map_neg]
  rfl

private theorem eval_slope (L : Eval) (W : ℕ → WeierstrassCurve Tate.K)
    (x x' y y' : ℕ → Tate.K) :
    L.e (fun i => (W i).toAffine.slope (x i) (x' i) (y i) (y' i)) =
      (L.curve W).toAffine.slope (L.e x) (L.e x') (L.e y) (L.e y') := by
  unfold WeierstrassCurve.Affine.slope
  rw [ite_eq, ite_eq, eval_negY, L.div, L.div]
  have he :
      L.e (fun i => 3 * x i ^ 2 + 2 * (W i).a₂ * x i + (W i).a₄ - (W i).a₁ * y i) =
      3 * L.e x ^ 2 + 2 * (L.curve W).a₂ * L.e x + (L.curve W).a₄ - (L.curve W).a₁ * L.e y := by
    change L.e (3 * x ^ 2 + 2 * (fun i => (W i).a₂) * x +
      (fun i => (W i).a₄) - (fun i => (W i).a₁) * y) = _
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    rfl
  have es (a b : ℕ → Tate.K) : L.e (fun i => a i - b i) = L.e a - L.e b := map_sub L.e a b
  rw [he, show L.e (fun i => (0 : Tate.K)) = 0 from map_zero L.e, es, es, es, eval_negY]

private theorem eval_addX (L : Eval) (W : ℕ → WeierstrassCurve Tate.K)
    (x x' m : ℕ → Tate.K) :
    L.e (fun i => (W i).toAffine.addX (x i) (x' i) (m i)) =
      (L.curve W).toAffine.addX (L.e x) (L.e x') (L.e m) := by
  change L.e (m ^ 2 + (fun i => (W i).a₁) * m - (fun i => (W i).a₂) - x - x') = _
  simp only [map_sub, map_mul, map_add, map_pow]
  rfl

private theorem eval_addY (L : Eval) (W : ℕ → WeierstrassCurve Tate.K)
    (x x' y m : ℕ → Tate.K) :
    L.e (fun i => (W i).toAffine.addY (x i) (x' i) (y i) (m i)) =
      (L.curve W).toAffine.addY (L.e x) (L.e x') (L.e y) (L.e m) := by
  unfold addY negAddY
  rw [eval_negY, eval_addX]
  let u := fun i => (W i).toAffine.addX (x i) (x' i) (m i)
  change (L.curve W).toAffine.negY _ (L.e (m * (u - x) + y)) = _
  rw [map_add, map_mul, map_sub, show L.e u = _ from eval_addX L W x x' m]

private theorem add_coords {F : Type} [Field F] [DecidableEq F] {E : WeierstrassCurve F}
    [E.IsElliptic] {A B : E.toAffine.Point} (hA : A ≠ 0) (hB : B ≠ 0) (hab : A + B ≠ 0) :
    let m := E.toAffine.slope A.xCoord B.xCoord A.yCoord B.yCoord
    (A + B).xCoord = E.toAffine.addX A.xCoord B.xCoord m ∧
      (A + B).yCoord = E.toAffine.addY A.xCoord B.xCoord A.yCoord m := by
  rcases A with _ | ⟨x, y, h⟩
  · exact (hA rfl).elim
  rcases B with _ | ⟨x', y', h'⟩
  · exact (hB rfl).elim
  have hxy : ¬ (x = x' ∧ y = E.toAffine.negY x' y') := by
    intro he
    apply hab
    rw [add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
    exact he
  rw [Point.add_some hxy]
  exact ⟨rfl, rfl⟩

variable {P P' : ∀ i, (W i).toAffine.Point} {Q Q' : V.toAffine.Point}

theorem Rel.zero (L : Eval) (he : L.curve W = V) :
    L.Rel (fun i => (0 : (W i).toAffine.Point)) (0 : V.toAffine.Point) :=
  L.rel_zero he

theorem Rel.neg (h : L.Rel P Q) : L.Rel (fun i => -P i) (-Q) := by
  by_cases hQ : Q = 0
  · rw [hQ, neg_zero]
    apply (L.rel_zero h.1).congr
    filter_upwards [h.2.1.mp hQ] with i hi
    rw [hi, neg_zero]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · simp only [neg_eq_zero, h.2.1]
  · simpa only [Point.xCoord_neg] using h.2.2.1
  · have he : L.e (fun i => (-P i).yCoord) =
        L.e (fun i => (W i).toAffine.negY (P i).xCoord (P i).yCoord) := by
      apply (L.eq _ _).mpr
      filter_upwards [h.nonzero hQ] with i hi using Point.yCoord_neg hi
    rw [he, eval_negY, h.1, h.2.2.1, h.2.2.2, Point.yCoord_neg hQ]

variable [∀ i, (W i).IsElliptic] [V.IsElliptic]

/-- The secant and tangent recipes transfer through evaluation, and the origin flag
detects a pair of opposite points separately. -/
theorem Rel.add (h : L.Rel P Q) (h' : L.Rel P' Q') :
    L.Rel (fun i => P i + P' i) (Q + Q') := by
  by_cases hQ : Q = 0
  · rw [hQ, zero_add]
    apply h'.congr
    filter_upwards [h.2.1.mp hQ] with i hi
    rw [hi, zero_add]
  by_cases hQ' : Q' = 0
  · rw [hQ', add_zero]
    apply h.congr
    filter_upwards [h'.2.1.mp hQ'] with i hi
    rw [hi, add_zero]
  have hz : Q + Q' = 0 ↔ ∀ᶠ i in Ω, P i + P' i = 0 := by
    simp only [add_eq_zero_iff_eq_neg]
    exact h.eq h'.neg
  by_cases hs : Q + Q' = 0
  · rw [hs]
    exact (L.rel_zero h.1).congr ((hz.mp hs).mono fun _ e => e.symm)
  have hp : ∀ᶠ i in Ω, P i + P' i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun e => hs (hz.mpr e))
  let m := fun i => (W i).toAffine.slope (P i).xCoord (P' i).xCoord (P i).yCoord (P' i).yCoord
  have hm : L.e m = V.toAffine.slope Q.xCoord Q'.xCoord Q.yCoord Q'.yCoord := by
    unfold m
    rw [eval_slope, h.1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2]
  have hcoords := add_coords hQ hQ' hs
  refine ⟨h.1, hz, ?_, ?_⟩
  · have he : L.e (fun i => (P i + P' i).xCoord) =
        L.e (fun i => (W i).toAffine.addX (P i).xCoord (P' i).xCoord (m i)) := by
      apply (L.eq _ _).mpr
      filter_upwards [h.nonzero hQ, h'.nonzero hQ', hp] with i hi hi' hs'
      exact (add_coords hi hi' hs').1
    rw [he, eval_addX, h.1, h.2.2.1, h'.2.2.1, hm, hcoords.1]
  · have he : L.e (fun i => (P i + P' i).yCoord) =
        L.e (fun i => (W i).toAffine.addY (P i).xCoord (P' i).xCoord (P i).yCoord (m i)) := by
      apply (L.eq _ _).mpr
      filter_upwards [h.nonzero hQ, h'.nonzero hQ', hp] with i hi hi' hs'
      exact (add_coords hi hi' hs').2
    rw [he, eval_addY, h.1, h.2.2.1, h'.2.2.1, h.2.2.2, hm, hcoords.2]

theorem Rel.sub (h : L.Rel P Q) (h' : L.Rel P' Q') :
    L.Rel (fun i => P i - P' i) (Q - Q') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Rel.nsmul (h : L.Rel P Q) (n : ℕ) :
    L.Rel (fun i => n • P i) (n • Q) := by
  induction n with
  | zero => simpa only [zero_nsmul] using L.rel_zero h.1
  | succ n ih => simpa only [succ_nsmul] using ih.add h

theorem Rel.zsmul (h : L.Rel P Q) (n : ℤ) :
    L.Rel (fun i => n • P i) (n • Q) := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul k
  | negSucc k =>
    simpa only [Int.negSucc_eq, neg_zsmul, ← Nat.cast_succ, natCast_zsmul] using (h.nsmul (k + 1)).neg

variable {ι : Type*} {A : ι → ∀ i, (W i).toAffine.Point} {B : ι → V.toAffine.Point}

theorem Rel.sum (L : Eval) (he : L.curve W = V) (s : Finset ι)
    (h : ∀ j ∈ s, L.Rel (A j) (B j)) :
    L.Rel (fun i => ∑ j ∈ s, A j i) (∑ j ∈ s, B j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using L.rel_zero he
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem Rel.sum_univ (L : Eval) (he : L.curve W = V) [Fintype ι]
    (h : ∀ j, L.Rel (A j) (B j)) :
    L.Rel (fun i => ∑ j, A j i) (∑ j, B j) :=
  Rel.sum L he Finset.univ fun j _ => h j

#print axioms Rel.zero
#print axioms Rel.neg
#print axioms Rel.add
#print axioms Rel.sub
#print axioms Rel.nsmul
#print axioms Rel.zsmul
#print axioms Rel.sum
#print axioms Rel.sum_univ

end PrimeTwists.Hecke.Eval
