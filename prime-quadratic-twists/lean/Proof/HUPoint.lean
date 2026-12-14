import HUBase

/-!
# Evaluating affine points and lifting complex points

The origin has no affine coordinates. We transfer the origin flag
separately, then use the Weierstrass equation for the affine case.
-/

noncomputable section
namespace PrimeTwists.Hecke.Eval
open Filter WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {L : Eval} {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}
  {P P' : ∀ i, (W i).toAffine.Point} {Q Q' : V.toAffine.Point}

private theorem point_ext {k : Type} [Field k] {C : WeierstrassCurve.Affine k}
    {A A' : C.Point} (hz : A = 0 ↔ A' = 0)
    (hx : A.xCoord = A'.xCoord) (hy : A.yCoord = A'.yCoord) : A = A' := by
  rcases A with _ | ⟨x, y, h⟩
  · exact (hz.mp rfl).symm
  rcases A' with _ | ⟨x', y', h'⟩
  · exact hz.mpr rfl
  rw [Point.xCoord_some, Point.xCoord_some] at hx
  rw [Point.yCoord_some, Point.yCoord_some] at hy
  subst x'
  subst y'
  rfl

theorem Rel.nonzero (h : L.Rel P Q) (hQ : Q ≠ 0) : ∀ᶠ i in Ω, P i ≠ 0 :=
  Ultrafilter.eventually_not.mpr (fun hz => hQ (h.2.1.mpr hz))

theorem Rel.congr (h : L.Rel P Q) (e : ∀ᶠ i in Ω, P i = P' i) : L.Rel P' Q := by
  refine ⟨h.1, h.2.1.trans ?_, Eq.trans ?_ h.2.2.1, Eq.trans ?_ h.2.2.2⟩
  · constructor
    · intro hz
      filter_upwards [hz, e] with i hi he using he.symm.trans hi
    · intro hz
      filter_upwards [hz, e] with i hi he using he.trans hi
  · apply (L.eq _ _).mpr
    filter_upwards [e] with i hi using congrArg Point.xCoord hi.symm
  · apply (L.eq _ _).mpr
    filter_upwards [e] with i hi using congrArg Point.yCoord hi.symm

theorem Rel.unique (h : L.Rel P Q) (h' : L.Rel P Q') : Q = Q' :=
  point_ext (h.2.1.trans h'.2.1.symm) (h.2.2.1.symm.trans h'.2.2.1)
    (h.2.2.2.symm.trans h'.2.2.2)

theorem Rel.eq (h : L.Rel P Q) (h' : L.Rel P' Q') :
    Q = Q' ↔ ∀ᶠ i in Ω, P i = P' i := by
  refine ⟨?_, fun e => (h.congr e).unique h'⟩
  rintro rfl
  by_cases hz : Q = 0
  · filter_upwards [h.2.1.mp hz, h'.2.1.mp hz] with i hi hi' using hi.trans hi'.symm
  have hx := (L.eq _ _).mp (h.2.2.1.trans h'.2.2.1.symm)
  have hy := (L.eq _ _).mp (h.2.2.2.trans h'.2.2.2.symm)
  filter_upwards [h.nonzero hz, h'.nonzero hz, hx, hy] with i hi hi' hix hiy
  exact point_ext (iff_of_false hi hi') hix hiy

theorem rel_zero (L : Eval) (he : L.curve W = V) :
    L.Rel (fun i => (0 : (W i).toAffine.Point)) (0 : V.toAffine.Point) := by
  refine ⟨he, iff_of_true rfl (Eventually.of_forall fun _ => rfl), ?_, ?_⟩
  · simp only [Point.xCoord_zero]
    exact map_zero _
  · simp only [Point.yCoord_zero]
    exact map_zero _

/-- Evaluate the two sides of the affine Weierstrass equation separately. -/
theorem equation (L : Eval) (he : L.curve W = V) (x y : ℕ → Tate.K) :
    V.toAffine.Equation (L.e x) (L.e y) ↔ ∀ᶠ i in Ω, (W i).toAffine.Equation (x i) (y i) := by
  have h := L.eq (y ^ 2 + (fun i => (W i).a₁) * x * y + (fun i => (W i).a₃) * y)
    (x ^ 3 + (fun i => (W i).a₂) * x ^ 2 + (fun i => (W i).a₄) * x + (fun i => (W i).a₆))
  simp only [map_add, map_mul, map_pow, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at h
  rw [← he]
  simp only [equation_iff]
  exact h

/-- Every sequence of points evaluates to a complex point. -/
theorem rel_exists (L : Eval) [V.IsElliptic] (he : L.curve W = V) (P : ∀ i, (W i).toAffine.Point) :
    ∃ Q : V.toAffine.Point, L.Rel P Q := by
  by_cases hz : ∀ᶠ i in Ω, P i = 0
  · exact ⟨0, (rel_zero L he).congr (hz.mono fun _ h => h.symm)⟩
  have hn : ∀ᶠ i in Ω, P i ≠ 0 := Ultrafilter.eventually_not.mpr hz
  have hv : V.toAffine.Equation (L.e fun i => (P i).xCoord) (L.e fun i => (P i).yCoord) := by
    apply (L.equation he _ _).mpr
    filter_upwards [hn] with i hi
    rcases h : P i with _ | ⟨x, y, hxy⟩
    · exact (hi h).elim
    · exact hxy.1
  have hs := equation_iff_nonsingular.mp hv
  exact ⟨Point.some _ _ hs, he, iff_of_false (Point.some_ne_zero hs) hz, rfl, rfl⟩

/-- Lift the coordinates and retain just the indices at which they give
a point. The origin supplies a value off that large set. -/
theorem rel_lift (L : Eval) [∀ i, (W i).IsElliptic] (he : L.curve W = V) (Q : V.toAffine.Point) :
    ∃ P : ∀ i, (W i).toAffine.Point, L.Rel P Q := by
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact ⟨_, rel_zero L he⟩
  obtain ⟨u, rfl⟩ := L.onto x
  obtain ⟨v, rfl⟩ := L.onto y
  have hv : ∀ᶠ i in Ω, (W i).toAffine.Nonsingular (u i) (v i) :=
    ((L.equation he _ _).mp hxy.1).mono fun _ h => equation_iff_nonsingular.mp h
  let P (i : ℕ) : (W i).toAffine.Point :=
    if hi : (W i).toAffine.Nonsingular (u i) (v i) then Point.some _ _ hi else 0
  have hp : ∀ᶠ i in Ω, P i ≠ 0 ∧ (P i).xCoord = u i ∧ (P i).yCoord = v i := by
    filter_upwards [hv] with i hi
    unfold P
    rw [dite_eq_left hi]
    exact ⟨Point.some_ne_zero hi, rfl, rfl⟩
  refine ⟨P, he, iff_of_false (Point.some_ne_zero hxy) ?_, ?_, ?_⟩
  · exact Ultrafilter.eventually_not.mp (hp.mono fun _ h => h.1)
  · exact (L.eq _ u).mpr (hp.mono fun _ h => h.2.1)
  · exact (L.eq _ v).mpr (hp.mono fun _ h => h.2.2)

#print axioms Rel.unique
#print axioms Rel.congr
#print axioms Rel.eq
#print axioms rel_exists
#print axioms rel_lift

end PrimeTwists.Hecke.Eval
