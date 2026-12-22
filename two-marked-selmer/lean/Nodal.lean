import Mathlib

/-!
# The distinguished shear at a nodal prime

This file checks the congruences needed to clear the denominators in the
four-slot transformation. The curve and its discriminant are those of
Mathlib. We work over residue rings, so each output has an integer lift.
The existence of a suitable prime for a given label, distinctness of marks
in the relevant range, and the subsequent counts are separate issues.
-/

namespace TwoMarked.Nodal

section Polynomials

variable {R : Type*} [CommRing R]

/-- The marked equation y² + (ax+b)y = (x-r)(x-s)(x-h). -/
def marked (a b r s h : R) : WeierstrassCurve R :=
  ⟨a, -(r+s+h), b, r*s+r*h+s*h, -(r*s*h)⟩

/-- Four times the completed-square cubic after x = u + X. -/
def shifted (a b r s h u : R) : Cubic R :=
  ⟨4, a^2 - 4*((r-u)+(s-u)+(h-u)),
    2*a*(a*u+b) + 4*((r-u)*(s-u)+(r-u)*(h-u)+(s-u)*(h-u)),
    (a*u+b)^2 - 4*(r-u)*(s-u)*(h-u)⟩

theorem shifted_eq (a b r s h u X : R) :
    let f := shifted a b r s h u
    f.a * X^3 + f.b * X^2 + f.c * X + f.d =
      4 * (u+X-r) * (u+X-s) * (u+X-h) + (a*(u+X)+b)^2 := by
  dsimp [shifted]
  ring

set_option maxHeartbeats 1000000 in
/-- The normalization factor is 16 for the discriminant of 4g. -/
theorem discr_eq (a b r s h u : R) :
    (shifted a b r s h u).discr = 16 * (marked a b r s h).Δ := by
  dsimp [Cubic.discr, shifted, marked, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end Polynomials

variable {p : ℕ} [Fact p.Prime]

/-- Reduction modulo p. -/
def red (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private theorem lift_unit {x : ZMod (p^2)} (hx : red p x ≠ 0) : IsUnit x := by
  have hp : p.Prime := Fact.out
  have hn : ¬p ∣ x.val := by
    intro hd
    have he := (CharP.cast_eq_zero_iff (ZMod p) p x.val).mpr hd
    apply hx
    calc
      red p x = red p (x.val : ZMod (p^2)) := by rw [ZMod.natCast_zmod_val]
      _ = 0 := by rw [map_natCast, he]
  have hu := (ZMod.isUnit_iff_coprime x.val (p^2)).mpr
    (((hp.coprime_iff_not_dvd).mpr hn).symm.pow_right 2)
  rwa [ZMod.natCast_zmod_val] at hu

private theorem residue_product {x y : ZMod (p^2)}
    (hx : red p x = 0) (hy : red p y = 0) : x*y = 0 := by
  have hval : ∀ t : ZMod (p^2), red p t = 0 → p ∣ t.val := by
    intro t ht
    apply (CharP.cast_eq_zero_iff (ZMod p) p t.val).mp
    rw [← map_natCast (red p), ZMod.natCast_zmod_val, ht]
  have hd : p^2 ∣ x.val * y.val := by
    exact dvd_trans (dvd_of_eq (pow_two p)) (mul_dvd_mul (hval x hx) (hval y hy))
  have he := (CharP.cast_eq_zero_iff (ZMod (p^2)) (p^2) _).mpr hd
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he

/-- A simple node in characteristic different from two with discriminant
zero modulo p² has constant term zero modulo p² at every lift. -/
theorem lift_node {f : Cubic (ZMod (p^2))} (htwo : (2 : ZMod p) ≠ 0)
    (hb : red p f.b ≠ 0) (hc : red p f.c = 0) (hd : red p f.d = 0)
    (hdisc : f.discr = 0) : f.d = 0 := by
  have hcc : f.c^2 = 0 := (pow_two f.c).trans (residue_product hc hc)
  have hdd : f.d^2 = 0 := (pow_two f.d).trans (residue_product hd hd)
  have hcd := residue_product hc hd
  have hu : IsUnit (4 * f.b^3) := by
    rw [show (4 : ZMod (p^2)) = 2^2 by ring]
    exact ((lift_unit (p := p) (x := 2) (by rw [map_ofNat]; exact htwo)).pow 2).mul
      ((lift_unit hb).pow 3)
  apply hu.mul_left_cancel
  rw [mul_zero]
  unfold Cubic.discr at hdisc
  linear_combination -hdisc + (f.b^2 - 4*f.a*f.c)*hcc - 27*f.a^2*hdd + 18*f.a*f.b*hcd

private theorem gaps {K : Type*} [Field K] {a l x y t : K}
    (h₂ : (2 : K) ≠ 0) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (he : l^2 = 4*x*y*t)
    (hd : 2*a*l + 4*(x*y+x*t+y*t) = 0) : x ≠ 0 ∧ y ≠ 0 ∧ t ≠ 0 := by
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2^2 by ring]; exact pow_ne_zero 2 h₂
  have hl : l ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at he
    rw [hz, mul_zero, zero_add] at hd
    have hz' := (mul_eq_zero.mp hd).resolve_left h₄
    rcases mul_eq_zero.mp he.symm with h | ht
    · rcases mul_eq_zero.mp h with h | hy
      · have hx := (mul_eq_zero.mp h).resolve_left h₄
        rw [hx, zero_mul, zero_mul, zero_add, zero_add] at hz'
        rcases mul_eq_zero.mp hz' with hy | ht
        · exact hxy (hx.trans hy.symm)
        · exact hxt (hx.trans ht.symm)
      · rw [hy, mul_zero, zero_mul, zero_add, add_zero] at hz'
        rcases mul_eq_zero.mp hz' with hx | ht
        · exact hxy (hx.trans hy.symm)
        · exact hyt (hy.trans ht.symm)
    · rw [ht, mul_zero, mul_zero, add_zero, add_zero] at hz'
      rcases mul_eq_zero.mp hz' with hx | hy
      · exact hxt (hx.trans ht.symm)
      · exact hyt (hy.trans ht.symm)
  have hn : 4*x*y*t ≠ 0 := he ▸ pow_ne_zero 2 hl
  exact ⟨fun h => hn (by rw [h, mul_zero, zero_mul, zero_mul]),
    fun h => hn (by rw [h, mul_zero, zero_mul]), fun h => hn (by rw [h, mul_zero])⟩

private theorem pair {R : Type*} [CommRing R] {x y t z v w : R}
    (hy : IsUnit y) (ht : IsUnit t) (he : z^2 = x*y*t)
    (hv : y*v = z) (hw : t*w = z) : v*w = x := by
  apply (hy.mul ht).mul_left_cancel
  calc
    _ = (y*v)*(t*w) := by ring
    _ = x*y*t := by rw [hv,hw,← pow_two,he]
    _ = _ := by ring

private theorem solve {R : Type*} [CommRing R] {x : R}
    (h : IsUnit x) (z : R) : ∃ v, x*v = z := by
  obtain ⟨y,hy⟩ := h.exists_right_inv
  exact ⟨y*z, by rw [← mul_assoc,hy,one_mul]⟩

/-- In this affine chart X,Y,Z,T are the four first coordinates, with all
four second coordinates set to one. A lower shear on coefficient columns
translates the corresponding argument. -/
def chart {R : Type*} [CommRing R] (a b r s h X Y Z T : R) :=
  Y*Z*T + X*(Y+Z+T) + a*X - r*Y - s*Z - h*T + b

/-- The constant term requires divisibility by p², and the four linear
terms require divisibility by p. All other entries have integral scaling. -/
theorem chart_translate {R : Type*} [CommRing R] (a b r s h u v w j X Y Z T : R) :
    chart a b r s h (X+u) (Y+v) (Z+w) (T+j) =
      Y*Z*T + X*(Y+Z+T) + v*Z*T + w*Y*T + j*Y*Z
      + (a+v+w+j)*X + (w*j-(r-u))*Y + (v*j-(s-u))*Z + (v*w-(h-u))*T
      + chart a b r s h u v w j := by
  unfold chart
  ring

private theorem shear {a l x y t : ZMod (p^2)}
    (h₂ : (2 : ZMod p) ≠ 0)
    (hxy : red p x ≠ red p y) (hxt : red p x ≠ red p t) (hyt : red p y ≠ red p t)
    (he : l^2 = 4*x*y*t)
    (hd : red p (2*a*l + 4*(x*y+x*t+y*t)) = 0) :
    ∃ v w j : ZMod (p^2), red p (a+v+w+j) = 0 ∧
      w*j = x ∧ v*j = y ∧ v*w = t ∧ l-x*v-y*w-t*j+v*w*j = 0 := by
  have he' := congrArg (red p) he
  simp only [map_mul, map_pow, map_ofNat] at he'
  have hd' := hd
  simp only [map_add, map_mul, map_ofNat] at hd'
  obtain ⟨hx,hy,ht⟩ := gaps h₂ hxy hxt hyt he' hd'
  have hu₂ := lift_unit (p := p) (x := 2) (by rw [map_ofNat]; exact h₂)
  obtain ⟨z,hz⟩ := solve hu₂ l
  obtain ⟨v,hv⟩ := solve (lift_unit hx) z
  obtain ⟨w,hw⟩ := solve (lift_unit hy) z
  obtain ⟨j,hj⟩ := solve (lift_unit ht) z
  have h₄ : IsUnit (4 : ZMod (p^2)) := by
    rw [show (4 : ZMod (p^2)) = 2^2 by ring]
    exact hu₂.pow 2
  have hsq : z^2 = x*y*t := by
    apply h₄.mul_left_cancel
    calc
      _ = (2*z)^2 := by ring
      _ = _ := by rw [hz, he]; ring
  have hzu : IsUnit z := by
    have hzu' : IsUnit (z^2) := by rw [hsq]; exact ((lift_unit hx).mul (lift_unit hy)).mul (lift_unit ht)
    obtain ⟨q, hq⟩ := hzu'.exists_right_inv
    exact IsUnit.of_mul_eq_one (z*q) (by rw [← mul_assoc, ← pow_two z]; exact hq)
  have hx' := pair (lift_unit hy) (lift_unit ht) hsq hw hj
  have hy' := pair (lift_unit hx) (lift_unit ht) (hsq.trans (show x*y*t = y*x*t by ring)) hv hj
  have ht' := pair (lift_unit hx) (lift_unit hy) (hsq.trans (show x*y*t = t*x*y by ring)) hv hw
  refine ⟨v,w,j,?_,hx',hy',ht',?_⟩
  · have eq : 4*z*(a+v+w+j) = 2*a*l+4*(x*y+x*t+y*t) := by
      linear_combination 2*a*hz - 4*v*hw - 4*w*hj - 4*j*hv + 4*y*ht' + 4*t*hx' + 4*x*hy'
    apply ((h₄.mul hzu).map (red p)).mul_left_cancel
    rw [←map_mul, eq, hd, mul_zero]
  · rw [ht', hv, hw, hj, ← hz]
    ring

/-- Under the actual nodal hypotheses on the translated completed-square
cubic and the discriminant condition on the Weierstrass curve, there exist
three shear parameters. The unscaled constant and the last three linear
coefficients vanish modulo p², and the first linear coefficient modulo p. -/
theorem distinguished (a b r s h u : ZMod (p^2)) (htwo : (2 : ZMod p) ≠ 0)
    (hrs : red p r ≠ red p s) (hrh : red p r ≠ red p h) (hsh : red p s ≠ red p h)
    (hΔ : (marked a b r s h).Δ = 0)
    (hb : red p (shifted a b r s h u).b ≠ 0)
    (hc : red p (shifted a b r s h u).c = 0)
    (hd : red p (shifted a b r s h u).d = 0) :
    ∃ v w j : ZMod (p^2), red p (a+v+w+j) = 0 ∧
      w*j = r-u ∧ v*j = s-u ∧ v*w = h-u ∧ chart a b r s h u v w j = 0 := by
  have he := lift_node htwo hb hc hd (by rw [discr_eq,hΔ,mul_zero])
  change (a*u+b)^2 - 4*(r-u)*(s-u)*(h-u) = 0 at he
  obtain ⟨v,w,j,hv,hw,hj,hk,hfinal⟩ :=
    shear (a := a) (x := r-u) (y := s-u) (t := h-u) htwo
      (by simpa only [map_sub, ne_eq, sub_left_inj] using hrs)
      (by simpa only [map_sub, ne_eq, sub_left_inj] using hrh)
      (by simpa only [map_sub, ne_eq, sub_left_inj] using hsh)
      (sub_eq_zero.mp he) hc
  refine ⟨v,w,j,hv,hw,hj,hk,?_⟩
  unfold chart
  linear_combination hfinal

/-- Integer version. The equality of polynomials exhibits an integral
quotient after translating by (u,v,w,j), substituting p times each chart
variable, and dividing by p². In particular the three unit pair terms and
an integral multiple of X survive in the first top slice. -/
theorem integral_chart (a b r s h u : ℤ) (htwo : (2 : ZMod p) ≠ 0)
    (hrs : (r : ZMod p) ≠ s) (hrh : (r : ZMod p) ≠ h) (hsh : (s : ZMod p) ≠ h)
    (hΔ : (p : ℤ)^2 ∣ (marked a b r s h).Δ)
    (hb : ¬ (p : ℤ) ∣ (shifted a b r s h u).b)
    (hc : (p : ℤ) ∣ (shifted a b r s h u).c)
    (hd : (p : ℤ) ∣ (shifted a b r s h u).d) :
    ∃ v w j m i k n d : ℤ, ∀ X Y Z T : ℤ,
      chart a b r s h (p*X+u) (p*Y+v) (p*Z+w) (p*T+j) =
        (p : ℤ)^2 * (p*Y*Z*T + X*(Y+Z+T) + v*Z*T + w*Y*T + j*Y*Z +
          m*X + i*Y + k*Z + n*T + d) := by
  have hΔ' := (ZMod.intCast_zmod_eq_zero_iff_dvd (marked a b r s h).Δ (p^2)).mpr
    (by simpa only [Nat.cast_pow] using hΔ)
  have hb' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb
  have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc
  have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  obtain ⟨v,w,j,hX,hY,hZ,hT,h0⟩ :=
    distinguished a b r s h u htwo
      (by simpa only [map_intCast] using hrs)
      (by simpa only [map_intCast] using hrh)
      (by simpa only [map_intCast] using hsh)
      (by simpa [marked, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] using hΔ')
      (by simpa [shifted, map_ofNat] using hb')
      (by simpa [shifted, map_ofNat] using hc')
      (by simpa [shifted, map_ofNat] using hd')
  let V : ℤ := v.val
  let W : ℤ := w.val
  let J : ℤ := j.val
  have hV : (V : ZMod (p^2)) = v := by simp [V]
  have hW : (W : ZMod (p^2)) = w := by simp [W]
  have hJ : (J : ZMod (p^2)) = j := by simp [J]
  have hm : (p : ℤ) ∣ a+V+W+J := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← map_intCast (red p)]
    simpa only [Int.cast_add,hV,hW,hJ] using hX
  have hi : (p : ℤ) ∣ W*J-(r-u) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← map_intCast (red p)]
    simp only [Int.cast_mul, Int.cast_sub,hW,hJ,hY,sub_self,map_zero]
  have hk : (p : ℤ) ∣ V*J-(s-u) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← map_intCast (red p)]
    simp only [Int.cast_mul, Int.cast_sub,hV,hJ,hZ,sub_self,map_zero]
  have hn : (p : ℤ) ∣ V*W-(h-u) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← map_intCast (red p)]
    simp only [Int.cast_mul, Int.cast_sub,hV,hW,hT,sub_self,map_zero]
  have hd0 : (p : ℤ)^2 ∣ chart a b r s h u V W J := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mp
    simpa only [chart, Int.cast_mul, Int.cast_sub, Int.cast_add,hV,hW,hJ] using h0
  obtain ⟨m,hm⟩ := hm
  obtain ⟨i,hi⟩ := hi
  obtain ⟨k,hk⟩ := hk
  obtain ⟨n,hn⟩ := hn
  obtain ⟨d,hd0⟩ := hd0
  refine ⟨V,W,J,m,i,k,n,d,?_⟩
  intro X Y Z T
  rw [chart_translate, hm, hi, hk, hn, hd0]
  ring

#print axioms distinguished
#print axioms integral_chart

end TwoMarked.Nodal
