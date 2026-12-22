import RepulsionReal
import RepulsionHeight

/-! # From the real partition to the canonical height gap

Points with zero ordinate occupy at most one place per pair of signs.
For other points the real partition forces a large abscissa of their
difference. It remains to show that homogeneous duplication of that
difference suffers no finite cancellation. -/

noncomputable section
namespace TwoMarked.Repulsion
open Component WeierstrassCurve WeierstrassCurve.Affine Real

abbrev Pair := ℤ × ℤ

/-- The integral short equation at the supplied coordinates. -/
def OnCurve (A B : ℤ) (z : Pair) : Prop := z.2^2 = z.1^3 + A*z.1+B

/-- Scaling on coordinates before changing the coefficients. -/
def scale (t : ℤ) (z : Pair) : Pair := (t^2*z.1,t^3*z.2)

/-- The point is needed only on the curve and when the discriminant
is nonzero. A total function keeps the indexing type simple. -/
def point (A B : ℤ) (z : Pair) : Points A B := by
  classical
  exact if h : (curve A B).toAffine.Nonsingular z.1 z.2 then .some _ _ h else 0

variable {A B t x y u v : ℤ} {z w : Pair}

lemma delta_scale (t A B : ℤ) :
    (short (t^4*A) (t^6*B)).Δ = t^12 * (short A B).Δ := by
  rw [disc_formula,disc_formula]; unfold disc; ring

lemma neq_delta_scale (ht : t ≠ 0) (hd : (short A B).Δ ≠ 0) :
    (short (t^4*A) (t^6*B)).Δ ≠ 0 := by
  rw [delta_scale]
  exact mul_ne_zero (pow_ne_zero _ ht) hd

lemma OnCurve.scale_iff (ht : t ≠ 0) :
    OnCurve (t^4*A) (t^6*B) (scale t z) ↔ OnCurve A B z := by
  unfold OnCurve scale
  dsimp
  rw [mul_pow,show (t^3)^2 = t^6 by ring,
    show (t^2*z.1)^3+t^4*A*(t^2*z.1)+t^6*B = t^6 * (z.1^3+A*z.1+B) by ring]
  exact mul_right_inj' (pow_ne_zero _ ht)

lemma OnCurve.real (h : OnCurve A B z) :
    (z.2:ℝ)^2 = (z.1:ℝ)^3 + (A:ℝ)*z.1+B := by
  unfold OnCurve at h
  exact_mod_cast h

lemma OnCurve.nonsingular (h : OnCurve A B z) (hd : (short A B).Δ ≠ 0) :
    (curve A B).toAffine.Nonsingular z.1 z.2 := by
  have := curve_elliptic hd
  rw [← Affine.equation_iff_nonsingular,Affine.equation_iff]
  simp [curve,short]
  unfold OnCurve at h
  exact_mod_cast h

lemma OnCurve.point_eq (h : OnCurve A B z) (hd : (short A B).Δ ≠ 0) :
    point A B z = .some _ _ (h.nonsingular hd) := by
  simp [point,h.nonsingular hd]

lemma OnCurve.rep (h : OnCurve A B z) (hd : (short A B).Δ ≠ 0) :
    Rep (point A B z) z.1 1 := by simp [Rep,h.point_eq hd]

/-- Abscissa of the difference, with the sign appropriate to subtraction. -/
def chord (z w : Pair) : ℚ :=
  (((z.2:ℚ)+w.2)/((z.1:ℚ)-w.1))^2 - z.1 - w.1

lemma chord_rep (hd : (short A B).Δ ≠ 0) (hz : OnCurve A B z) (hw : OnCurve A B w)
    (hne : z.1 ≠ w.1) : (point A B z - point A B w).xRep = ![chord z w,1] := by
  have hq : (z.1:ℚ) ≠ w.1 := by exact_mod_cast hne
  rw [hz.point_eq hd,hw.point_eq hd,Point.xRep_sub_of_X_ne _ _ hq]
  congr 1
  simp [curve,short,chord]
  field_simp
  ring

lemma chord_scale (ht : t ≠ 0) (z w : Pair) :
    chord (scale t z) (scale t w) = (t:ℚ)^2 * chord z w := by
  have ht' : (t:ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  simp [chord,scale,← mul_add,← mul_sub]
  rw [mul_div_mul_comm,show (t:ℚ)^3/t^2 = t by field_simp]
  ring

def PrimitiveOrbit {A B : ℤ} (P : Points A B) : Prop :=
  ∀ u v : ℤ, Rep P u v → IsCoprime u v →
    ∀ n : ℕ, IsCoprime (orbit A B u v n).1 (orbit A B u v n).2

/-- The form consumed by the spherical packing argument, including
positivity to cover the case of torsion. -/
def Gap (P Q : Points A B) : Prop :=
  0 < (P-Q).canonicalHeight ∧
  max P.canonicalHeight Q.canonicalHeight ≤ (P-Q).canonicalHeight

private lemma rep_scaled_chord (ht : t ≠ 0) (hd : (short A B).Δ ≠ 0)
    (hz : OnCurve A B z) (hw : OnCurve A B w) (hne : z.1 ≠ w.1)
    (h : Rep (point A B z - point A B w) u v) :
    Rep (point (t^4*A) (t^6*B) (scale t z) - point (t^4*A) (t^6*B) (scale t w)) (t^2*u) v := by
  have hne' : (scale t z).1 ≠ (scale t w).1 :=
    fun he => hne (mul_left_cancel₀ (pow_ne_zero _ ht) he)
  unfold Rep at h ⊢
  rw [chord_rep hd hz hw hne] at h
  rw [chord_rep (neq_delta_scale ht hd) ((OnCurve.scale_iff ht).mpr hz)
    ((OnCurve.scale_iff ht).mpr hw) hne',chord_scale ht]
  simp at h
  simp [h]
  ring

private lemma rep_real_chord (hd : (short A B).Δ ≠ 0)
    (hz : OnCurve A B z) (hw : OnCurve A B w) (hne : z.1 ≠ w.1)
    (h : Rep (point A B z - point A B w) u v) (hc : IsCoprime u v) :
    v ≠ 0 ∧ (u:ℝ) = v * ((((z.2:ℝ)+w.2)/((z.1:ℝ)-w.1))^2 - z.1 - w.1) := by
  unfold Rep at h
  rw [chord_rep hd hz hw hne] at h
  simp at h
  constructor
  · intro hv
    have hu : u = 0 := Int.cast_eq_zero.mp (by rw [h,hv]; simp : (u:ℚ) = 0)
    rw [hu,hv] at hc
    exact not_isCoprime_zero_zero hc
  · simpa [chord] using congrArg (fun q : ℚ => (q:ℝ)) h

/-- If the difference has no finite cancellation in its reduced model,
the real colour alone finishes the proof of repulsion. -/
theorem gap_of_arch {N : ℕ} {i : ArchIndex N (resolution N)}
    (ht : t ≠ 0) (hd : (short A B).Δ ≠ 0)
    (hz : OnCurve A B z) (hw : OnCurve A B w) (hne : z ≠ w)
    (hz' : ArchSpec A B z.1 z.2 i) (hw' : ArchSpec A B w.1 w.2 i)
    (hfin : PrimitiveOrbit (point A B z - point A B w)) :
    Gap (point (t^4*A) (t^6*B) (scale t z)) (point (t^4*A) (t^6*B) (scale t w)) := by
  let S := ((2:ℝ)^i.1.val)^2
  have hs : 1 ≤ S := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hsN : S ≤ ((2:ℝ)^N)^2 := by
    unfold S
    gcongr
    · norm_num
    · exact Nat.le_of_lt_succ i.1.isLt
  have htz : AtScale A B z.1 (2^i.1.val) := hz'.1
  have htw : AtScale A B w.1 (2^i.1.val) := hw'.1
  have ha : |(A:ℝ)| ≤ S^2 := by
    unfold S; rw [← pow_mul]; exact htz.2.1
  have hb : |(B:ℝ)| ≤ S^3 := by
    unfold S; rw [← pow_mul]; exact htz.2.2.1
  have hh : ((z.1:ℝ),(z.2:ℝ)) ≠ ((w.1:ℝ),(w.2:ℝ)) := by
    simp only [ne_eq,Prod.mk.injEq,Int.cast_inj]
    exact fun he => hne (Prod.ext he.1 he.2)
  obtain ⟨hx,hy⟩ := arch_gap hz.real hw.real hz' hw' hh
  have hx' : z.1 ≠ w.1 := by exact_mod_cast hx
  obtain ⟨u,v,hrep,hc,_⟩ := primitive_exists (point A B z - point A B w)
  obtain ⟨hv,hval⟩ := rep_real_chord hd hz hw hx' hrep hc
  have hbound : ((resolution N:ℝ)^2-2)*S*|(v:ℝ)| ≤ |(u:ℝ)| := by
    rw [hval,abs_mul,mul_comm |(v:ℝ)|]
    exact mul_le_mul_of_nonneg_right (hy.trans (le_abs_self _)) (abs_nonneg _)
  have := curve_elliptic (neq_delta_scale ht hd)
  have hl := (rep_scaled_chord ht hd hz hw hx' hrep).canonical_lower ht hs hsN
    ha hb hd hbound hv (hfin u v hrep hc)
  have hp : 0 < log S + 2*log 2 :=
    add_pos_of_nonneg_of_pos (log_nonneg hs) (by positivity)
  refine ⟨hp.trans_le hl,le_trans (max_le ?_ ?_) hl⟩
  · exact (((OnCurve.scale_iff ht).mpr hz).rep (neq_delta_scale ht hd)).canonical_upper
      ht hs ha hb hd htz.1
  · exact (((OnCurve.scale_iff ht).mpr hw).rep (neq_delta_scale ht hd)).canonical_upper
      ht hs ha hb hd htw.1

private lemma zero_ordinate_eq (hz : OnCurve A B z) (hw : OnCurve A B w)
    (hz₀ : z.2 = 0) (hw₀ : w.2 = 0)
    (hx : Aligned z.1 w.1)
    (hf : Aligned (3*(z.1:ℝ)^2+A) (3*(w.1:ℝ)^2+A)) : z = w := by
  have hz' := hz.real
  have hw' := hw.real
  rw [hz₀,Int.cast_zero] at hz'
  rw [hw₀,Int.cast_zero] at hw'
  have he : ((z.1:ℝ)-w.1)*((z.1:ℝ)^2+z.1*w.1+(w.1:ℝ)^2+A) = 0 := by
    linarith
  refine Prod.ext ?_ (hz₀.trans hw₀.symm)
  by_contra hn
  have h' : (z.1:ℝ) ≠ w.1 := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := secant hx hf
  rw [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h'),abs_zero] at h₂
  have hd := abs_pos.mpr (sub_ne_zero.mpr h')
  exact (mul_pos hd (hd.trans_le h₁)).not_ge h₂

abbrev RealColor (N : ℕ) := (Bool × Bool) ⊕ ArchIndex N (resolution N)

def Colored {N : ℕ} (A B : ℤ) (z : Pair) : RealColor N → Prop
  | .inl i => z.2 = 0 ∧ i.1 = decide (0 ≤ (z.1:ℝ)) ∧ i.2 = decide (0 ≤ 3*(z.1:ℝ)^2+A)
  | .inr i => ArchSpec A B z.1 z.2 i

lemma exists_color {N : ℕ} (ha : |(A:ℝ)| ≤ ((2:ℝ)^N)^4) (hb : |(B:ℝ)| ≤ ((2:ℝ)^N)^6)
    (hx : |(z.1:ℝ)| ≤ ((2:ℝ)^N)^2) (hy : |(z.2:ℝ)| ≤ ((2:ℝ)^N)^3) :
    ∃ i : RealColor N, Colored A B z i := by
  by_cases hz : z.2 = 0
  · exact ⟨.inl (decide (0 ≤ (z.1:ℝ)),decide (0 ≤ 3*(z.1:ℝ)^2+A)),hz,rfl,rfl⟩
  · obtain ⟨i,hi⟩ := exists_archIndex (resolution N) hx ha hb
      (by exact_mod_cast Int.one_le_abs hz) hy
    exact ⟨.inr i,hi⟩

theorem gap_of_color {N : ℕ} {i : RealColor N}
    (ht : t ≠ 0) (hd : (short A B).Δ ≠ 0)
    (hz : OnCurve A B z) (hw : OnCurve A B w) (hne : z ≠ w)
    (hz' : Colored A B z i) (hw' : Colored A B w i)
    (hfin : PrimitiveOrbit (point A B z - point A B w)) :
    Gap (point (t^4*A) (t^6*B) (scale t z)) (point (t^4*A) (t^6*B) (scale t w)) := by
  cases i with
  | inr i => exact gap_of_arch ht hd hz hw hne hz' hw' hfin
  | inl i =>
    obtain ⟨hz₀,h₁,h₂⟩ := hz'
    obtain ⟨hw₀,h₃,h₄⟩ := hw'
    exact (hne (zero_ordinate_eq hz hw hz₀ hw₀ (aligned_of_decide (h₁.symm.trans h₃))
      (aligned_of_decide (h₂.symm.trans h₄)))).elim

end TwoMarked.Repulsion
