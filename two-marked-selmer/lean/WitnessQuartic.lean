import WitnessTangent

/-! Every root modulo p reconstructs a half in the short model.
Consequently the three marked tangent quartics have no local or rational root. -/

noncomputable section
open WeierstrassCurve
open scoped Classical
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

lemma short_half (hp : 101 ≤ p) {c : Pair p} (hc : (roots c).card = 3)
    {T Y n : ZMod p} (he : Y^2 = cubic c T)
    (hq : (n^2-T)^2 - 4*(T^2+c.1+T*n^2-2*Y*n) = 0) :
    locate c (T,Y) ∈ (dbl (E c)).range := by
  let X := (n^2-T)/2
  let Z := Y+n*(X-T)
  have hx : 2*X = n^2-T := mul_div_cancel₀ _ (nonzero_two hp)
  have hx2 : X^2 = T^2+c.1+T*n^2-2*Y*n := by
    apply mul_left_cancel₀ (show (4 : ZMod p) ≠ 0 by
      rw [show (4:ZMod p) = 2^2 by ring]; exact pow_ne_zero _ (nonzero_two hp))
    linear_combination hq + (2*X+n^2-T)*hx
  have hn : 2*Z*n = 3*X^2+c.1 := by
    unfold Z
    linear_combination hx2 - (2*X-T)*hx
  have hz : (short c).Nonsingular X Z := by
    rw [smooth hp (Or.inl hc)]
    unfold cubic at he ⊢
    unfold Z
    linear_combination he + (X-T)*hx2 - (X-T)*X*hx
  have hne : Z ≠ (short c).negY X Z := by
    intro h
    simp only [Affine.negY,short,zero_mul,sub_zero] at h
    have h₀ : 2*Z = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
    rw [Affine.nonsingular_iff'] at hz
    simp only [short, zero_mul, mul_zero, add_zero, zero_sub, ne_eq, neg_eq_zero] at hz
    obtain h | h := hz.2
    · exact h (by linear_combination n*h₀ - hn)
    · exact h h₀
  have hs : (short c).slope X X Z Z = n := by
    rw [Affine.slope_of_Y_ne rfl hne,div_eq_iff (sub_ne_zero.mpr hne)]
    simp only [Affine.negY,short]
    linear_combination -hn
  refine ⟨-Affine.Point.some _ _ hz,?_⟩
  change -Affine.Point.some _ _ hz + -Affine.Point.some _ _ hz = _
  rw [← neg_add,Affine.Point.add_self_of_Y_ne' hne,neg_neg]
  symm
  apply locate_of_coord
  rw [hs]
  apply Prod.ext <;> dsimp [Affine.negAddY,Affine.addX,short,Z]
  · linear_combination hx
  · linear_combination n*hx

lemma quartic_shift (hp : 101 ≤ p) (x : Residue p) (t m : ZMod p) :
    let n := m + x.1/2
    let T := (mark x t).1
    let Y := (mark x t).2
    (n^2-T)^2 - 4*(T^2+(base x).1+T*n^2-2*Y*n) =
      quartic x.1 x.2.1 (reducedModel x).a₄ t m := by
  have h₂ := nonzero_two hp
  have h₁₂ : (12 : ZMod p) ≠ 0 := by
    rw [show (12:ZMod p) = 3*2^2 by ring]
    exact mul_ne_zero (nonzero_three hp) (pow_ne_zero _ h₂)
  dsimp [quartic,mark,base,reducedModel]
  field_simp
  ring

lemma notDouble (hp : 101 ≤ p) {x : Residue p} (hx : x ∈ splitGood p)
    {t : ZMod p} (ht : t = x.2.2.1 ∨ t = x.2.2.2 ∨ t = -x.2.2.1 - x.2.2.2) :
    locate (base x) (mark x t) ∉ (dbl (E (base x))).range := by
  obtain ⟨ha,hb,hc⟩ := ((splitGood_iff x).mp hx).2
  rcases ht with rfl | rfl | rfl
  · exact ha
  · exact hb
  · rintro ⟨R,he⟩
    change R+R = thirdMark x at he
    have e := third_relation hp hx
    rw [← he] at e
    apply hc
    refine ⟨-R-secondMark x,?_⟩
    change -R-secondMark x + (-R-secondMark x) = firstMark x - secondMark x
    calc
      _ = -(R+R) - secondMark x - secondMark x := by abel
      _ = _ := by rw [← e, add_sub_cancel_right]

lemma noQuartic_mod (hp : 101 ≤ p) {x : Residue p} (hx : x ∈ splitGood p)
    {t : ZMod p} (ht : t = x.2.2.1 ∨ t = x.2.2.2 ∨ t = -x.2.2.1-x.2.2.2) (m : ZMod p) :
    quartic x.1 x.2.1 (reducedModel x).a₄ t m ≠ 0 := by
  intro h
  apply notDouble hp hx ht
  apply short_half hp ((splitGood_iff x).mp hx).1 (n := m+x.1/2)
  · change ((x.1*t+x.2.1)/2)^2 = cubic (base x) (t+x.1^2/12)
    rw [cubic_label hp]
    have hprod : (t-x.2.2.1)*(t-x.2.2.2)*(t+x.2.2.1+x.2.2.2) = 0 := by
      rcases ht with rfl | rfl | rfl <;> ring
    rw [hprod,zero_add,div_pow,show (2:ZMod p)^2 = 4 by ring]
  · exact (quartic_shift hp x t m).trans h

theorem noQuartic_padic (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p)
    {t : ℤ} (ht : t = x.2.2.1 ∨ t = x.2.2.2 ∨ t = third x) (m : ℚ_[p]) :
    quartic (x.1 : ℚ_[p]) x.2.1 (model x).a₄ t m ≠ 0 := by
  intro h
  obtain ⟨z,hz⟩ := reduce_tangent m h
  have ht' : (t : ZMod p) = (x.2.2.1 : ZMod p) ∨
      (t : ZMod p) = x.2.2.2 ∨ (t : ZMod p) = -x.2.2.1 - x.2.2.2 := by
    rcases ht with rfl | rfl | rfl <;> simp [third]
  apply noQuartic_mod hp hx ht' z
  simpa [reducedModel,Frequency.residue,model,third] using hz

theorem noQuartic (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p)
    {t : ℤ} (ht : t = x.2.2.1 ∨ t = x.2.2.2 ∨ t = third x) (m : ℚ) :
    quartic (x.1 : ℚ) x.2.1 (model x).a₄ t m ≠ 0 := by
  intro h
  apply noQuartic_padic hp hx ht (algebraMap ℚ ℚ_[p] m)
  simpa only [quartic,map_zero,map_pow,map_mul,map_add,map_sub,map_ofNat,map_intCast] using
    congrArg (algebraMap ℚ ℚ_[p]) h

#print axioms noQuartic
end TwoMarked.Witness
