import LocalLiftRealMass

/-! Uniform coefficient bounds for the real representatives, including
arbitrarily small ordinates near the discriminant locus. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift.RealPlace
open TwoMarked.Orbit WeierstrassCurve WeierstrassCurve.Affine Matrix

variable {a b r s x y : ℝ}

lemma mark_bound (hr : |r| ≤ 1) (hs : |s| ≤ 1) : |-r-s| ≤ 2 := by
  have := abs_sub (-r) s
  rw [abs_neg] at this
  linarith

lemma root_bound (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (hx : g (E a b r s) x = 0) : |x| ≤ 8 := by
  by_contra! h
  have he : 4*((x-r)*(x-s)*(x-(-r-s))) = -(a*x+b)^2 := by
    simp only [g,G,b₂,b₄,b₆,E] at hx
    linear_combination hx
  have hm (q : ℝ) (hq : |q| ≤ 2) : |x|/2 ≤ |x-q| := by
    linarith [abs_sub_abs_le_abs_sub x q]
  have hu : |a*x+b| ≤ 2*|x| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg x) ha]
  have hlim : 4*(|x|/2*(|x|/2)*(|x|/2)) ≤ (2*|x|)^2 := by
    calc
      _ ≤ 4*(|x-r| *|x-s| *|x-(-r-s)|) := by
        gcongr
        · exact hm _ (by linarith)
        · exact hm _ (by linarith)
        · exact hm _ (mark_bound hr hs)
      _ = |a*x+b|^2 := by
        have he' := congrArg abs he
        simpa only [abs_mul,abs_neg,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)] using he'
      _ ≤ _ := by gcongr
  linarith only [hlim,mul_pos (sub_pos.mpr h) (sq_pos_of_pos (show (0:ℝ) < |x| by linarith))]

lemma product_bounds (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (hx : |x| ≤ 8) (hc : curve a b r s x y) :
    |y| ≤ 64 ∧ |x-r| ≤ 10 ∧ |x-s| ≤ 10 ∧ |x-(-r-s)| ≤ 10 ∧
    |x-r| *(|x-s| *|x-(-r-s)|) ≤ |y| *73 := by
  have h1 : |x-r| ≤ 10 := by linarith [abs_sub x r]
  have h2 : |x-s| ≤ 10 := by linarith [abs_sub x s]
  have h3 : |x-(-r-s)| ≤ 10 := by linarith [abs_sub x (-r-s),mark_bound hr hs]
  have hh : |x-r| *(|x-s| *|x-(-r-s)|) = |y| *|y+(a*x+b)| := by
    rw [← abs_mul,← abs_mul,← abs_mul,← mul_assoc, ← show _ = _ from hc]
    ring_nf
  have hl : |a*x+b| ≤ 9 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg x) ha]
  have hy : |y| ≤ 64 := by
    by_contra! hy
    have h4 : 55 < |y+(a*x+b)| := by
      linarith [abs_sub_abs_le_abs_sub y (-(a*x+b)) |>.trans_eq (by rw [sub_neg_eq_add] : |y - -(a*x+b)| = |y+(a*x+b)|),
        abs_neg (a*x+b)]
    have hlim : |x-r| *(|x-s| *|x-(-r-s)|) ≤ 10*(10*10) := by gcongr
    rw [hh] at hlim
    linarith only [hlim,hy,h4,mul_pos (sub_pos.mpr hy) (sub_pos.mpr h4)]
  refine ⟨hy,h1,h2,h3,?_⟩
  rw [hh]
  exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le y (a*x+b)]) (abs_nonneg y)

lemma allocate_real {d e f : ℝ} (hy : y ≠ 0) (hy1 : |y| ≤ 64)
    (hd : |d| ≤ 10) (he : |e| ≤ 10) (hf : |f| ≤ 10)
    (h : |d| * (|e| * |f|) ≤ |y| * 73) :
    ∃ u v w : ℝ, u * (v * w) = y ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      |u| ≤ 64 ∧ |v| ≤ 64 ∧ |w| ≤ 64 ∧
      |d/u| ≤ 64 ∧ |e/v| ≤ 64 ∧ |f/w| ≤ 64 := by
  have hsmall {d : ℝ} (hd : |d| ≤ 10) : ‖d/64^2‖ ≤ 1 := by
    norm_num [Real.norm_eq_abs,abs_div]
    linarith
  obtain ⟨u,v,w,hf',hu,hv,hw,hu1,hv1,hw1,h1,h2,h3⟩ :=
    allocate (y:=y/64^3) (div_ne_zero hy (by norm_num))
      (by norm_num [Real.norm_eq_abs,abs_div]; linarith) (hsmall hd) (hsmall he) (hsmall hf)
      (by norm_num [Real.norm_eq_abs,abs_div]; linarith [abs_nonneg y])
  have hbig {u : ℝ} (hu1 : ‖u‖ ≤ 1) : |64*u| ≤ 64 := by
    rw [Real.norm_eq_abs] at hu1
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
    linarith
  have hdiv {u d : ℝ} (hdu : ‖d/64^2/u‖ ≤ 1) : |d/(64*u)| ≤ 64 := by
    rw [Real.norm_eq_abs] at hdu
    rw [show d/(64*u) = 64*(d/64^2/u) by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring]
    exact hbig (Real.norm_eq_abs _ ▸ hdu)
  exact ⟨64*u,64*v,64*w,by linear_combination 64^3*hf',
    mul_ne_zero (by norm_num) hu,mul_ne_zero (by norm_num) hv,mul_ne_zero (by norm_num) hw,
    hbig hu1,hbig hv1,hbig hw1,hdiv h1,hdiv h2,hdiv h3⟩

theorem point_lift (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (hx : |x| ≤ 8) (hy : y ≠ 0) (hc : curve a b r s x y) :
    ∃ g : Fin 4 → Orbit.Small ℝ, factor g * (-y) = 1 ∧
      ∀ i j, |transform g (CQ a r s x y) i j| ≤ 64 := by
  obtain ⟨hy',h1,h2,h3,hprod⟩ := product_bounds ha hb hr hs hx hc
  obtain ⟨u,v,w,hf,hu,hv,hw,hu1,hv1,hw1,hd,he,hq⟩ :=
    allocate_real hy hy' h1 h2 h3 hprod
  refine ⟨lift u v w,by rw [factor_lift,hf];field_simp,?_⟩
  rw [← hf, normalized hu hv hw]
  have ha1 : |a| ≤ 64 := by linarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha1,hu1,hv1,hw1,hd,he,hq]

variable [(E a b r s).IsElliptic]

lemma generic_oval (P : (E a b r s).toAffine.Point) (hP : ¬IsDouble P) :
    ∃ x y : ℝ, ∃ H : (E a b r s).toAffine.Nonsingular x y, ∃ Q : (E a b r s).toAffine.Point,
      P+(Q+Q) = Point.some x y H ∧ y ≠ 0 ∧ (x-r)*(x-s)*(x-(-r-s)) ≠ 0 ∧
      ∃ L U, g (E a b r s) L = 0 ∧ g (E a b r s) U = 0 ∧ L < x ∧ x < U := by
  obtain ⟨R,hR,hmax⟩ := max_root (E a b r s)
  obtain ⟨h,h'⟩ := classify hR hmax
  have hP' := mt (h.double_iff P).mpr hP
  rcases h' with hlow | ⟨L,U,hLU,hUR,hfac⟩
  · cases P with
    | zero => exact (hP' trivial).elim
    | some x y H =>
      exact (hlow x (lt_of_not_ge hP')).not_ge ((sq_nonneg _).trans_eq
        ((complete (E a b r s) x y).mp H.1)) |>.elim
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := (Set.Ioo_infinite hLU).exists_notMem_finset {r,s,-r-s}
  have hc : (x-r)*(x-s)*(x-(-r-s)) ≠ 0 := by
    simpa [mul_eq_zero,sub_eq_zero,or_assoc] using hx
  have hpos : 0 < g (E a b r s) x := by
    rw [hfac]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hl)) (sub_neg.mpr hu))
      (sub_neg.mpr (hu.trans hUR))
  have H := affine_point (W:=E a b r s) (x:=x) (Real.sq_sqrt hpos.le)
  obtain ⟨Q,hQ⟩ := h.same_lower (P:=P) (Q:=Point.some x _ H) hP' (hu.trans hUR).not_ge
  refine ⟨x,_,H,Q,by rw [hQ,add_neg_cancel_left],?_,hc,L,U,by rw [hfac];ring,by rw [hfac];ring,hl,hu⟩
  intro hy
  have he := equation_curve.mp H.1
  rw [curve,hy] at he
  exact hc (by simpa using he.symm)

lemma generic_real
    (P : (E a b r s).toAffine.Point) (hP : ¬IsDouble P) :
    ∃ x y : ℝ, ∃ H : (E a b r s).toAffine.Nonsingular x y, ∃ Q : (E a b r s).toAffine.Point,
      P+(Q+Q) = Point.some x y H ∧ y ≠ 0 ∧ (x-r)*(x-s)*(x-(-r-s)) ≠ 0 := by
  obtain ⟨x,y,H,Q,hQ,hy,hc,-⟩ := generic_oval P hP
  exact ⟨x,y,H,Q,hQ,hy,hc⟩

lemma generic_lower (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (P : (E a b r s).toAffine.Point) (hP : ¬IsDouble P) :
    ∃ x y : ℝ, ∃ H : (E a b r s).toAffine.Nonsingular x y, ∃ Q : (E a b r s).toAffine.Point,
      P+(Q+Q) = Point.some x y H ∧ y ≠ 0 ∧ (x-r)*(x-s)*(x-(-r-s)) ≠ 0 ∧ |x| ≤ 8 := by
  obtain ⟨x,y,H,Q,hQ,hy,hc,L,U,hL,hU,hl,hu⟩ := generic_oval P hP
  exact ⟨x,y,H,Q,hQ,hy,hc,abs_le.mpr ⟨(abs_le.mp (root_bound ha hb hr hs hL)).1.trans hl.le,
    hu.le.trans (abs_le.mp (root_bound ha hb hr hs hU)).2⟩⟩

/-- At unit label height, every coset modulo doubles admits a representative
with all sixteen entries bounded by 64. -/
theorem bounded (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (P : (E a b r s).toAffine.Point) :
    ∃ B : Mat ℝ, Represents P B ∧ label B = (a,b,r,s) ∧ ∀ i j, |B i j| ≤ 64 := by
  suffices hh : ∃ B : Mat ℝ, Represents P B ∧ ∀ i j, |B i j| ≤ 64 by
    obtain ⟨B,hB,h⟩ := hh
    exact ⟨B,hB,hB.label_eq,h⟩
  by_cases hp : IsDouble P
  · refine ⟨B0 a b r s,Or.inl ⟨hp,rfl⟩,?_⟩
    have hrs : |r+s| ≤ 64 := by linarith [abs_add_le r s]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B0,hrs] <;> linarith
  obtain ⟨x,y,H,Q,hQ,hy,hc,hx⟩ := generic_lower ha hb hr hs P hp
  obtain ⟨g,hg,hb'⟩ := point_lift ha hb hr hs hx hy (equation_curve.mp H.1)
  exact ⟨_,Or.inr ⟨hp,x,y,H,Q,hQ,hy,hc,g,hg,rfl⟩,hb'⟩

end TwoMarked.LocalLift.RealPlace

#print axioms TwoMarked.LocalLift.RealPlace.bounded
