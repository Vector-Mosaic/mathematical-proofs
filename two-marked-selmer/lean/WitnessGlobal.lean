import WitnessReduction
import UpperCount

/-! Algebraic consequences of the local tests for the original rational curve. -/

noncomputable section
open WeierstrassCurve
open scoped WeierstrassCurve Classical
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

theorem irred_rational (hp : 101 ≤ p) {x : Label}
    (hx : Frequency.residue p x ∈ irredGood p) : ¬ UpperBound.Reducible x := by
  intro h
  obtain ⟨t,ht⟩ := UpperBound.scaled_root h
  unfold UpperBound.ScaledRoot third at ht
  have e := congrArg (fun a : ℤ => (a : ZMod p)) ht
  push_cast at e
  apply no_root hp hx ((t : ZMod p)/4)
  have h₄ : (4 : ZMod p) ≠ 0 := by
    rw [show (4:ZMod p) = 2^2 by ring]
    exact pow_ne_zero _ (nonzero_two hp)
  dsimp [Frequency.residue]
  field_simp
  linear_combination e

theorem noTwo (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ irredGood p)
    (P : ((model x)⁄ℚ).toAffine.Point) (h : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨z,y,hzy⟩
  · rfl
  rw [← eq_neg_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq] at h
  apply False.elim
  apply irred_rational hp hx
  refine ⟨z,?_⟩
  have he := (Affine.equation_iff _ _).mp hzy.1
  have hn := h.2
  simp only [Affine.negY,UpperBound.cubic,model,third,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, algebraMap_int_eq, eq_intCast] at he hn ⊢
  push_cast at he hn ⊢
  linear_combination -he + (2*y+x.1*z+x.2.1)/4*hn

def thirdMark (x : Residue p) : E (base x) := locate (base x) (mark x (-x.2.2.1-x.2.2.2))

lemma locate_point {c z : Pair p} (hn : locate c z ≠ 0) :
    ∃ h : (short c).Nonsingular z.1 z.2, locate c z = Affine.Point.some _ _ h := by
  unfold locate at *
  split
  · rename_i h; exact ⟨h,rfl⟩
  · rename_i h; exact (hn (dite_eq_right h)).elim

lemma locate_of_coord {c z : Pair p} {X Y : ZMod p} (h : (short c).Nonsingular X Y)
    (he : z = (X,Y)) : locate c z = Affine.Point.some _ _ h := by
  subst z
  simp only [locate,dite_eq_left h]

lemma third_relation (hp : 101 ≤ p) {x : Residue p} (hx : x ∈ splitGood p) :
    firstMark x + secondMark x = -thirdMark x := by
  obtain ⟨hn,hm,_⟩ := separated_of_indep ((splitGood_iff x).mp hx).2
  obtain ⟨hP,eP⟩ := locate_point hn
  obtain ⟨hQ,eQ⟩ := locate_point hm
  let P := mark x x.2.2.1
  let Q := mark x x.2.2.2
  let W := short (base x)
  have hneq : P.1 ≠ Q.1 := by simpa [P,Q,mark] using distinct_marks (Or.inl hx)
  have hslope : W.slope P.1 Q.1 P.2 Q.2 = x.1/2 := by
    rw [Affine.slope_of_X_ne hneq, div_eq_iff (sub_ne_zero.mpr hneq)]
    dsimp [P,Q,mark]
    ring
  have h₂ := nonzero_two hp
  have h₁₂ : (12 : ZMod p) ≠ 0 := by
    rw [show (12:ZMod p) = 3*2^2 by ring]
    exact mul_ne_zero (nonzero_three hp) (pow_ne_zero _ h₂)
  unfold firstMark secondMark thirdMark
  rw [eP,eQ,Affine.Point.add_of_X_ne' hneq,neg_inj]
  symm
  apply locate_of_coord
  change _ = (W.addX P.1 Q.1 (W.slope P.1 Q.1 P.2 Q.2),
    W.negAddY P.1 Q.1 P.2 (W.slope P.1 Q.1 P.2 Q.2))
  rw [hslope]
  apply Prod.ext <;> dsimp [W,P,Q,mark,Affine.addX,Affine.negAddY,short] <;> field_simp <;> ring

theorem noRepeated (hp : 101 ≤ p) {x : Label}
    (hx : Frequency.residue p x ∈ splitGood p) : ¬ UpperBound.Repeated x := by
  let u := Frequency.residue p x
  have h := ((splitGood_iff u).mp hx).2
  have e := third_relation hp hx
  change firstMark u + secondMark u = -thirdMark u at e
  rintro (he | he | he)
  · apply distinct_marks (Or.inl hx)
    exact congrArg (fun t : ℤ => (t : ZMod p)) he
  · have ha : u.2.2.1 = -u.2.2.1-u.2.2.2 := by
      simpa [u, Frequency.residue,third] using congrArg (fun t : ℤ => (t : ZMod p)) he
    have eq : firstMark u = thirdMark u := by unfold firstMark thirdMark; rw [← ha]
    rw [← eq] at e
    apply h.2.1
    refine ⟨-firstMark u,?_⟩
    change -firstMark u + -firstMark u = secondMark u
    exact (congrArg (_ + ·) e.symm).trans (neg_add_cancel_left ..)
  · have ha : u.2.2.2 = -u.2.2.1-u.2.2.2 := by
      simpa [u, Frequency.residue,third] using congrArg (fun t : ℤ => (t : ZMod p)) he
    have eq : secondMark u = thirdMark u := by unfold secondMark thirdMark; rw [← ha]
    rw [← eq] at e
    apply h.1
    refine ⟨-secondMark u,?_⟩
    change -secondMark u + -secondMark u = firstMark u
    rw [add_comm] at e
    exact (congrArg (_ + ·) e.symm).trans (neg_add_cancel_left ..)

#print axioms noTwo
#print axioms noRepeated
end TwoMarked.Witness
