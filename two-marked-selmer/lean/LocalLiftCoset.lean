import LocalLiftFinite

/-!
Produce generic affine representatives of every class by translating by
doubles with arbitrarily large x-coordinates. No openness assumption.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Polynomial WeierstrassCurve WeierstrassCurve.Affine TwoMarked.Orbit

variable {p : ℕ} [Fact p.Prime]

lemma sqrt_hensel {q : ℚ_[p]} (hq : ‖q‖ < 1) :
    ∃ v : ℚ_[p], v^2 = 1+4*q := by
  let c : ℤ_[p] := ⟨q,hq.le⟩
  let f : Polynomial ℤ_[p] := X^2+X-C c
  have hh : ‖f.aeval (0 : ℤ_[p])‖ < ‖f.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simp [f]
    exact hq
  obtain ⟨u,hu,-⟩ := hensels_lemma hh
  have hu' : u^2+u-c = 0 := by simpa [f] using hu
  have he := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hu'
  push_cast at he
  change (u : ℚ_[p])^2+u-q = 0 at he
  exact ⟨1+2*(u : ℚ_[p]), by linear_combination 4*he⟩

lemma small_for (p : ℕ) [hp : Fact p.Prime] (M : ℝ) :
    ∃ s : ℚ_[p], s ≠ 0 ∧ ‖s‖ < 1 ∧ M < ‖(16*s^2)⁻¹‖ := by
  let N := max M 1
  have hn1 : 1 ≤ N := le_max_right _ _
  have hn : 0 < N := zero_lt_one.trans_le hn1
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hn) (Padic.norm_p_lt_one (p := p))
  let s := (p : ℚ_[p])^n
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hs : s ≠ 0 := pow_ne_zero _ hp0
  have hsn : ‖s‖ < N⁻¹ := by simpa [s, norm_pow] using hn'
  have hs1 := hsn.trans_le (inv_le_one_of_one_le₀ hn1)
  refine ⟨s, hs, hs1, (le_max_left M 1).trans_lt ?_⟩
  have hs2 : 0 < ‖16*s^2‖ := norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  rw [norm_inv, lt_inv_comm₀ hn hs2, norm_mul, norm_pow]
  have h16 : ‖(16 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 16
  exact ((mul_le_of_le_one_left (sq_nonneg _) h16).trans
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) hs1.le)).trans_lt hsn

lemma square_root_large {c d e s : ℚ_[p]} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    ∃ V, V^2 = G c d e (16*s^2)⁻¹ := by
  have h32 : ‖(32 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 32
  have h256 : ‖(256 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 256
  have h := add_le (add_le (mul_le hc hs1.le)
      (mul_le (mul_le h32 hd) (pow_le hs1.le 3)))
      (mul_le (mul_le h256 he) (pow_le hs1.le 5))
  have hq : ‖s*(c*s+32*d*s^3+256*e*s^5)‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) h).trans_lt hs1
  obtain ⟨v,hv⟩ := sqrt_hensel hq
  refine ⟨v/(32*s^3), ?_⟩
  rw [div_pow, hv]
  unfold G
  field_simp
  ring

theorem large_double (W : WeierstrassCurve ℚ_[p])
    (hc : ‖W.b₂‖ ≤ 1) (hd : ‖W.b₄‖ ≤ 1) (he : ‖W.b₆‖ ≤ 1) (M : ℝ) :
    ∃ x y, ∃ P : W.toAffine.Nonsingular x y, M < ‖x‖ ∧ IsDouble (Point.some x y P) := by
  obtain ⟨s,hs,hs1,hsx⟩ := small_for p M
  obtain ⟨V,hV⟩ := square_root_large hc hd he hs hs1
  let x := (16*s^2)⁻¹
  let y := (V-W.a₁*x-W.a₃)/2
  have hy : 2*y+W.a₁*x+W.a₃ = V := by dsimp [y]; ring
  have hx : 1 < ‖16*x‖ := by
    rw [show 16*x = (s^2)⁻¹ by dsimp [x]; field_simp, norm_inv]
    apply one_lt_inv₀ (norm_pos_iff.mpr (pow_ne_zero 2 hs)) |>.mpr
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs1 (by decide)
  have hx' : 1 < ‖4*x‖ := hx.trans_le (by
    rw [show 16*x = 4*(4*x) by ring,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) four_bound)
  have hv : V ≠ 0 := by
    intro h
    apply leading_nonzero hc hd he hx'
    exact hV.symm.trans (by simp [h])
  have hP : W.toAffine.Nonsingular x y := by
    rw [nonsingular_iff, complete, hy]
    exact ⟨hV, Or.inr fun hz => hv (by linear_combination hz - hy)⟩
  exact ⟨x,y,hP,hsx,near_infinity hc hd he hP hx⟩

def xCoord {K : Type} [Field K] {W : Affine K} : W.Point → K
  | .zero => 0
  | .some x _ _ => x

/-- Every coset modulo doubling admits a representative outside any prescribed finite set. -/
theorem avoid (W : WeierstrassCurve ℚ_[p])
    (hc : ‖W.b₂‖ ≤ 1) (hd : ‖W.b₄‖ ≤ 1) (he : ‖W.b₆‖ ≤ 1)
    (P : W.toAffine.Point) {S : Set W.toAffine.Point} (hS : S.Finite) :
    ∃ Q : W.toAffine.Point, P+(Q+Q) ∉ S := by
  let f := fun R : W.toAffine.Point => ‖xCoord (R-P)‖
  obtain ⟨M,hM⟩ := (hS.image f).bddAbove
  obtain ⟨x,y,h,hx,Q,hQ⟩ := large_double W hc hd he M
  refine ⟨Q,?_⟩
  intro hbad
  have hb : f (P+(Q+Q)) ≤ M := hM (Set.mem_image_of_mem _ hbad)
  unfold f at hb
  rw [add_sub_cancel_left, hQ] at hb
  exact hx.not_ge hb

def atXY {K : Type} [Field K] (W : Affine K) (x y : K) : W.Point :=
  if h : W.Nonsingular x y then Point.some x y h else 0

theorem marked_coset {a b r s : ℚ_[p]}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (P : (E a b r s).toAffine.Point) :
    ∃ x y, ∃ R : (E a b r s).toAffine.Nonsingular x y,
    ∃ Q : (E a b r s).toAffine.Point, P+(Q+Q) = Point.some x y R ∧
        y ≠ 0 ∧ (x-r)*(x-s)*(x-(-r-s)) ≠ 0 := by
  let W := E a b r s
  let f := fun t => atXY W.toAffine t 0
  let g := fun t => atXY W.toAffine t (-(a*t+b))
  let S : Set W.toAffine.Point := {0, f r, f s, f (-r-s), g r, g s, g (-r-s)}
  have hS : S.Finite := by simp [S]
  obtain ⟨hc,hd,he⟩ := integral_b ha hb hr hs
  obtain ⟨Q,hQ⟩ := avoid W hc hd he P hS
  cases h : P + (Q+Q) with
  | zero =>
    exfalso
    apply hQ
    rw [h]
    exact Set.mem_insert _ _
  | some x y R =>
    have hh := equation_curve.mp R.1
    have hn : (x-r)*(x-s)*(x-(-r-s)) ≠ 0 := by
      intro hz
      have hxy : y*(y+(a*x+b)) = 0 := by
        unfold curve at hh; linear_combination hh + hz
      have hd1 : x = r ∨ x = s ∨ x = -r-s := by
        simpa [mul_eq_zero, sub_eq_zero, or_assoc] using hz
      have hd2 : y = 0 ∨ y = -(a*x+b) :=
        (mul_eq_zero.mp hxy).imp_right eq_neg_of_add_eq_zero_left
      apply hQ
      rw [h]
      have heq : Point.some x y R = atXY W.toAffine x y := (dite_eq_left R).symm
      rw [heq]
      rcases hd1 with hx|hx|hx <;> rcases hd2 with hy|hy <;>
        simp [S,f,g,hy,hx]
    have hy : y ≠ 0 := by
      intro hz; apply hn
      unfold curve at hh; rw [← hh, hz]; ring
    exact ⟨x,y,R,Q,h,hy,hn⟩

theorem finite_lift {a b r s : ℚ_[p]}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (P : (E a b r s).toAffine.Point) (hP : ¬IsDouble P) :
    ∃ x y, ∃ R : (E a b r s).toAffine.Nonsingular x y,
    ∃ Q : (E a b r s).toAffine.Point, P+(Q+Q) = Point.some x y R ∧
        y ≠ 0 ∧ (x-r)*(x-s)*(x-(-r-s)) ≠ 0 ∧
        Lifted 4 a b r s x y ∧ (p ≠ 2 → Lifted 1 a b r s x y) := by
  obtain ⟨x,y,R,Q,h,hy,hrst⟩ := marked_coset ha hb hr hs P
  have hR : ¬IsDouble (Point.some x y R) := by
    rintro ⟨T,hT⟩
    apply hP
    exact ⟨T-Q, by rw [show (T-Q)+(T-Q) = T+T-(Q+Q) by abel, hT, ← h, add_sub_cancel_right]⟩
  exact ⟨x,y,R,Q,h,hy,hrst, at_four ha hb hr hs R hR hy, fun hp => at_odd hp ha hb hr hs R hR hy⟩

end TwoMarked.LocalLift
