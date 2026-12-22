import ComponentShort
import RepulsionIterate
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
import Mathlib.NumberTheory.Height.NumberField

/-! # Homogeneous integer coordinates and canonical heights

We may compare the real bounds with the canonical height on the original
curve even when each point was first divided by a different integral scale.
All changes of coordinates below are on projective abscissas. -/

noncomputable section
namespace TwoMarked.Repulsion
open Component WeierstrassCurve WeierstrassCurve.Affine Real Filter

abbrev curve (A B : ℤ) := short (A:ℚ) (B:ℚ)
abbrev Points (A B : ℤ) := (curve A B).toAffine.Point

lemma disc_formula {R : Type*} [CommRing R] (A B : R) :
    (short A B).Δ = -16 * disc A B := by
  simp [short,Δ,b₂,b₄,b₆,b₈,disc]
  ring

lemma curve_delta (A B : ℤ) : (curve A B).Δ = ((short A B).Δ : ℚ) := by
  simp [curve,disc_formula,disc]

lemma curve_elliptic {A B : ℤ} (hd : (short A B).Δ ≠ 0) : (curve A B).IsElliptic := by
  rw [isElliptic_iff,curve_delta,isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr hd

lemma one_le_disc {A B : ℤ} (hd : (short A B).Δ ≠ 0) : 1 ≤ |disc (A:ℝ) B| := by
  have h : disc A B ≠ 0 := fun he => hd (by rw [disc_formula,he,mul_zero])
  have he : disc (A:ℝ) B = ((disc A B : ℤ):ℝ) := by simp [disc]
  have hn : ((1:ℤ):ℝ) ≤ ((|disc A B|:ℤ):ℝ) := Int.cast_le.mpr (Int.one_le_abs h)
  simpa only [Int.cast_one,Int.cast_abs,← he] using hn

/-- Allow all homogeneous representatives, including nonprimitive ones.
Both coordinates may vanish in the bare algebraic identity. -/
def Rep {W : Affine ℚ} (P : W.Point) (u v : ℤ) : Prop :=
  (u:ℚ)*P.xRep 1 = (v:ℚ)*P.xRep 0

variable {W : Affine ℚ} {P : W.Point} {u v r s t A B : ℤ}

lemma Rep.cross (h : Rep P u v) (h' : Rep P r s) : u*s = v*r := by
  cases P with
  | zero =>
    simp [Rep,Point.xRep] at h h'
    simp [show v = 0 by exact_mod_cast h.symm, show s = 0 by exact_mod_cast h'.symm]
  | some x y hP =>
    simp [Rep] at h h'
    have : (u:ℚ)*s = (v:ℚ)*r := by rw [h,h']; ring
    exact_mod_cast this

lemma mass_pos_of_primitive (hc : IsCoprime u v) : 0 < mass (u:ℝ) v := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hv : v ≠ 0 := by rintro rfl; exact not_isCoprime_zero_zero hc
    exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hv)) (le_max_right _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hu)) (le_max_left _ _)

/-- Primitive coordinates minimize the ordinary maximum norm. -/
lemma primitive_le (hc : IsCoprime u v) (he : u*s = v*r) (hpos : 0 < mass (r:ℝ) s) :
    mass (u:ℝ) v ≤ mass (r:ℝ) s := by
  obtain ⟨a,b,hab⟩ := hc
  let k := a*r+b*s
  have hr : r = k*u := by
    unfold k
    linear_combination -r*hab - b*he
  have hs : s = k*v := by
    unfold k
    linear_combination -s*hab + a*he
  have hk : k ≠ 0 := by
    intro hk
    rw [hr,hs,hk] at hpos
    simp [mass] at hpos
  have hk' : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [hr,hs]
  simp only [mass,Int.cast_mul,abs_mul]
  exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) hk')
    (le_mul_of_one_le_left (abs_nonneg _) hk')

theorem primitive_exists (P : W.Point) : ∃ u v : ℤ, Rep P u v ∧ IsCoprime u v ∧
    P.naiveHeight = log (mass (u:ℝ) v) := by
  cases P with
  | zero => exact ⟨1,0,by simp [Rep,Point.xRep],isCoprime_one_left,by simp [mass,←Point.zero_def]⟩
  | some x y hP =>
    refine ⟨x.num,x.den,?_,x.isCoprime_num_den,?_⟩
    · simp [Rep,mul_comm]
    · rw [Point.naiveHeight_eq_logHeight,Point.xRep_some,← Height.logHeight₁_eq_logHeight,
        Rat.logHeight₁_eq_log_max]
      simp [mass]

private lemma mass_scale {u v : ℤ} (ht : t ≠ 0) :
    mass ((t^2*u:ℤ):ℝ) v ≤ |(t:ℝ)|^2 * mass (u:ℝ) v := by
  have h : (1:ℝ) ≤ |(t:ℝ)| := by exact_mod_cast Int.one_le_abs ht
  simp only [mass,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
  apply max_le
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
  · exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))

private lemma mass_scale_pos {u v : ℤ} (ht : t ≠ 0) (h : 0 < mass (u:ℝ) v) :
    0 < mass ((t^2*u:ℤ):ℝ) v := by
  simp only [mass,lt_max_iff,abs_pos,Int.cast_ne_zero] at h ⊢
  exact h.imp_left (mul_ne_zero (pow_ne_zero _ ht))

lemma Rep.height_upper (h : Rep P (t^2*u) v) (ht : t ≠ 0) (hpos : 0 < mass (u:ℝ) v) :
    P.naiveHeight ≤ log (|(t:ℝ)|^2) + log (mass (u:ℝ) v) := by
  obtain ⟨a,b,hp,hc,hh⟩ := primitive_exists P
  rw [hh,←log_mul (show |(t:ℝ)|^2 ≠ 0 by positivity) hpos.ne']
  exact log_le_log (mass_pos_of_primitive hc)
    ((primitive_le hc (hp.cross h) (mass_scale_pos ht hpos)).trans (mass_scale ht))

lemma Rep.height_lower (h : Rep P (t^2*u) v) (ht : t ≠ 0) (hc : IsCoprime u v) :
    log (mass (u:ℝ) v) ≤ log (|(t:ℝ)|^2) + P.naiveHeight := by
  obtain ⟨a,b,hp,hc',hh⟩ := primitive_exists P
  have he : v*a = u*(t^2*b) := by rw [← h.cross hp]; ring
  have hs := mass_scale_pos (u:=b) (v:=a) ht
    (by rw [mass,max_comm]; exact mass_pos_of_primitive hc')
  have h' := (primitive_le hc.symm he hs).trans (mass_scale ht)
  rw [hh,← log_mul (show |(t:ℝ)|^2 ≠ 0 by positivity) (mass_pos_of_primitive hc').ne']
  apply log_le_log (mass_pos_of_primitive hc)
  simpa only [mass,max_comm |(v:ℝ)|, max_comm |(b:ℝ)|] using h'

lemma Rep.double {P : Points A B} (h : Rep P u v) :
    Rep (2 • P) (num A B u v) (den A B u v) := by
  cases P with
  | zero =>
    simp [Rep,Point.xRep] at h
    have hv : v = 0 := by exact_mod_cast h.symm
    simp [Rep,←Point.zero_def,hv,den]
  | some x y hP =>
    simp [Rep] at h
    have he : y^2 = x^3+(A:ℚ)*x+B := by
      simpa [Affine.equation_iff,curve,short] using hP.1
    have hh : ((den A B u v : ℤ):ℚ) = v^4*(4*y^2) := by
      unfold den
      push_cast
      rw [h,he]
      ring
    unfold Rep
    rw [two_smul]
    by_cases hy : y = (curve A B).toAffine.negY x y
    · rw [Point.xRep_add_self_of_Y_eq hP hy]
      simp [Affine.negY,curve,short] at hy
      have hy' : y = 0 := by linarith
      simp [hh,hy']
    · rw [Point.xRep_add_self_of_Y_ne hP hy]
      have hy' : y ≠ 0 := by
        rintro rfl
        exact hy (by simp [Affine.negY,curve,short])
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one]
      rw [hh]
      simp [curve,short,b₂,b₄,b₆,b₈,num,h]
      have hden : 4*x^3+2*(2*(A:ℚ))*x+4*B = 4*y^2 := by rw [he]; ring
      rw [hden]
      field_simp
      ring

lemma Rep.double_scaled {P : Points (t^4*A) (t^6*B)} (h : Rep P (t^2*u) v) (ht : t ≠ 0) :
    Rep (2 • P) (t^2 * num A B u v) (den A B u v) := by
  have hd := h.double
  have hn : num (t^4*A) (t^6*B) (t^2*u) v = t^6*(t^2*num A B u v) := by
    unfold num; ring
  have he : den (t^4*A) (t^6*B) (t^2*u) v = t^6*den A B u v := by
    unfold den; ring
  rw [hn,he] at hd
  unfold Rep at hd ⊢
  rw [Int.cast_mul,Int.cast_mul (t^6) (den A B u v),mul_assoc,mul_assoc] at hd
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (pow_ne_zero _ ht)) hd

/-- Unreduced orbit of an integral pair. -/
def orbit (A B u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (u,v)
  | n+1 =>
    let z := orbit A B u v n
    (num A B z.1 z.2,den A B z.1 z.2)

lemma orbit_doubles (A B u v : ℤ) :
    Doubles A B (fun n => (orbit A B u v n).1) (fun n => (orbit A B u v n).2) := by
  constructor <;> intro n <;> simp [orbit,num,den]

lemma Rep.orbit_rep {P : Points A B} (h : Rep P u v) (n : ℕ) :
    Rep ((2^n) • P) (orbit A B u v n).1 (orbit A B u v n).2 := by
  induction n with
  | zero => simpa [orbit] using h
  | succ n ih =>
    rw [pow_succ' (2:ℕ),mul_smul]
    exact ih.double

lemma Rep.orbit_scaled {P : Points (t^4*A) (t^6*B)} (h : Rep P (t^2*u) v) (ht : t ≠ 0)
    (n : ℕ) : Rep ((2^n) • P) (t^2*(orbit A B u v n).1) (orbit A B u v n).2 := by
  induction n with
  | zero => simpa [orbit] using h
  | succ n ih =>
    rw [pow_succ' (2:ℕ),mul_smul]
    exact ih.double_scaled ht

variable {S : ℝ}

lemma Rep.canonical_upper {P : Points (t^4*A) (t^6*B)}
    [(curve (t^4*A) (t^6*B)).IsElliptic] (h : Rep P (t^2*u) 1) (ht : t ≠ 0)
    (hs : 1 ≤ S) (ha : |(A:ℝ)| ≤ S^2) (hb : |(B:ℝ)| ≤ S^3)
    (hd : (short A B).Δ ≠ 0) (hu : |(u:ℝ)| ≤ S) :
    P.canonicalHeight ≤ log S + 2*log 2 := by
  have hl := P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow
  have htend := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_div_atTop
    (log (|(t:ℝ)|^2))
  have hlim := hl.sub htend
  rw [sub_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards with n
  have h₀ := orbit_doubles A B u 1
  have hpos := h₀.pos hs ha hb (one_le_disc hd) (by simp [orbit,mass]) n
  have h₁ := h₀.upper hs ha hb (one_le_disc hd) hu (by simp [orbit]) n
  have h₂ := (h.orbit_scaled ht n).height_upper ht hpos
  rw [← sub_div,div_le_iff₀ (by positivity)]
  linarith

lemma Rep.canonical_lower {N : ℕ} {P : Points (t^4*A) (t^6*B)}
    [(curve (t^4*A) (t^6*B)).IsElliptic] (h : Rep P (t^2*u) v) (ht : t ≠ 0)
    (hs : 1 ≤ S) (hsN : S ≤ ((2:ℝ)^N)^2)
    (ha : |(A:ℝ)| ≤ S^2) (hb : |(B:ℝ)| ≤ S^3) (hd : (short A B).Δ ≠ 0)
    (hu : ((resolution N:ℝ)^2-2)*S*|(v:ℝ)| ≤ |(u:ℝ)|) (hv : v ≠ 0)
    (hc : ∀ n, IsCoprime (orbit A B u v n).1 (orbit A B u v n).2) :
    log S + 2*log 2 ≤ P.canonicalHeight := by
  have hl := P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow
  have htend := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_div_atTop
    (log (|(t:ℝ)|^2))
  have hlim := htend.add hl
  rw [zero_add] at hlim
  apply ge_of_tendsto hlim
  have hv' : 1 ≤ |(v:ℝ)| := by exact_mod_cast Int.one_le_abs hv
  filter_upwards [(orbit_doubles A B u v).lower hs hsN ha hb (one_le_disc hd) hu hv'] with n hn
  have h₂ := (h.orbit_scaled ht n).height_lower ht (hc n)
  rw [← add_div,le_div_iff₀ (by positivity)]
  linarith

end TwoMarked.Repulsion
