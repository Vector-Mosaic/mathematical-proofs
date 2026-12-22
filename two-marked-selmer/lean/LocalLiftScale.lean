import LocalLiftFinite

/-! A weighted change of label induces an isomorphism on actual point groups. -/
noncomputable section
namespace TwoMarked.LocalLift
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] {a b r s m x y : K}

abbrev scaled (m a b r s : K) : Affine K :=
  (E (m*a) (m^3*b) (m^2*r) (m^2*s)).toAffine

lemma neg_coord : (scaled m a b r s).negY (m^2*x) (m^3*y) =
    m^3*(E a b r s).toAffine.negY x y := by
  simp only [scaled,negY,E]; ring

lemma nonsingular_scaled (hm : m ≠ 0) :
    (scaled m a b r s).Nonsingular (m^2*x) (m^3*y) ↔
    (E a b r s).toAffine.Nonsingular x y := by
  have h1 : m^3 ≠ 0 := pow_ne_zero _ hm
  have h2 : m^4 ≠ 0 := pow_ne_zero _ hm
  have h3 : m^6 ≠ 0 := pow_ne_zero _ hm
  rw [nonsingular_iff,nonsingular_iff,equation_iff,equation_iff]
  simp only [scaled,E]
  refine and_congr ?_ (or_congr (not_congr ?_) (not_congr ?_))
  · conv_rhs => rw [← mul_right_inj' h3]
    ring_nf
  · conv_rhs => rw [← mul_right_inj' h2]
    ring_nf
  · conv_rhs => rw [← mul_right_inj' h1]
    ring_nf

def scalePoint (hm : m ≠ 0) : (E a b r s).toAffine.Point → (scaled m a b r s).Point
  | .zero => .zero
  | .some _ _ P => .some _ _ ((nonsingular_scaled hm).mpr P)

lemma scalePoint_bijective (hm : m ≠ 0) : Function.Bijective
    (scalePoint (a:=a) (b:=b) (r:=r) (s:=s) hm) := by
  constructor
  · intro P Q h
    cases P <;> cases Q <;> simp only [scalePoint, Point.some.injEq] at h ⊢
    · contradiction
    · contradiction
    · exact ⟨mul_left_cancel₀ (pow_ne_zero _ hm) h.1, mul_left_cancel₀ (pow_ne_zero _ hm) h.2⟩
  · rintro (_|⟨u,v,P⟩)
    · exact ⟨.zero,rfl⟩
    · have hu := mul_div_cancel₀ u (pow_ne_zero 2 hm)
      have hv := mul_div_cancel₀ v (pow_ne_zero 3 hm)
      have hP := (nonsingular_scaled (a:=a) (b:=b) (r:=r) (s:=s) (x:=u/m^2) (y:=v/m^3) hm).mp
        (by rw [hu,hv]; exact P)
      exact ⟨.some _ _ hP, mk_equal _ _ _ hu hv⟩

variable [DecidableEq K]

lemma slope_scaled (hm : m ≠ 0) (X Y : K) :
    (scaled m a b r s).slope (m^2*x) (m^2*X) (m^3*y) (m^3*Y) =
    m*(E a b r s).toAffine.slope x X y Y := by
  have h2 := pow_ne_zero 2 hm
  have h3 := pow_ne_zero 3 hm
  unfold Affine.slope
  simp only [neg_coord, mul_right_inj' h2, mul_right_inj' h3]
  split
  · split
    · simp
    · rw [← mul_sub]
      simp only [scaled,E]
      field_simp
      ring
  · rw [← mul_sub, ← mul_sub, mul_div_mul_comm, show m^3 / m^2 = m by field_simp]

lemma scalePoint_add (hm : m ≠ 0) (P Q : (E a b r s).toAffine.Point) :
    scalePoint hm (P+Q) = scalePoint hm P + scalePoint hm Q := by
  cases P with
  | zero => simp [Point.add_def, Point.add, scalePoint]
  | some x₁ y₁ P =>
    cases Q with
    | zero => simp [Point.add_def, Point.add, scalePoint]
    | some x₂ y₂ Q =>
      have he : m^2*x₁=m^2*x₂ ∧ m^3*y₁=(scaled m a b r s).negY (m^2*x₂) (m^3*y₂) ↔
            x₁=x₂ ∧ y₁=(E a b r s).toAffine.negY x₂ y₂ := by
        rw [neg_coord,mul_right_inj' (pow_ne_zero 2 hm),mul_right_inj' (pow_ne_zero 3 hm)]
      by_cases h : x₁=x₂ ∧ y₁=(E a b r s).toAffine.negY x₂ y₂
      · rw [Point.add_of_Y_eq h.1 h.2]
        simp only [scalePoint, Point.zero_def, Point.add_of_Y_eq (he.mpr h).1 (he.mpr h).2]
      · rw [Point.add_some h]
        simp only [scalePoint, Point.add_some (mt he.mp h), Point.some.injEq]
        rw [slope_scaled hm]
        simp only [scaled,addX,addY,negAddY,negY,E]
        constructor <;> ring

def scaling (hm : m ≠ 0) :
    (E a b r s).toAffine.Point ≃+ (scaled m a b r s).Point :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (scalePoint hm) (scalePoint_add hm))
    (scalePoint_bijective hm)

theorem scale_double_iff (hm : m ≠ 0) (P : (E a b r s).toAffine.Point) :
    IsDouble (scalePoint hm P) ↔ IsDouble P := by
  let f := scaling (a:=a) (b:=b) (r:=r) (s:=s) hm
  change IsDouble (f P) ↔ _
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨f.symm Q, by rw [← map_add,h,AddEquiv.symm_apply_apply]⟩
  · rintro ⟨Q,rfl⟩
    exact ⟨f Q,(map_add f _ _).symm⟩
end TwoMarked.LocalLift
