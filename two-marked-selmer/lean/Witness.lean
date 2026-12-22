import WitnessGroup

/-! Explicit residue tests with positive density, proved without Hasse's theorem. -/

noncomputable section
open Finset WeierstrassCurve
open scoped Classical

namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

/-- The marked point at r in short coordinates. -/
def mark (x : Residue p) (r : ZMod p) : Pair p :=
  (r+x.1^2/12, (x.1*r + x.2.1)/2)

/-- Recover the short cubic by the chord formula, including on the diagonal. -/
def base (x : Residue p) : Pair p :=
  let P := mark x x.2.2.1
  let Q := mark x x.2.2.2
  let u := x.1/2*(P.2+Q.2) - (P.1^2 + P.1*Q.1 + Q.1^2)
  (u, P.2^2 - P.1^3 - u*P.1)

theorem cubic_label (hp : 101 ≤ p) (x : Residue p) (t : ZMod p) :
    cubic (base x) (t+x.1^2/12) =
    (t-x.2.2.1)*(t-x.2.2.2)*(t+x.2.2.1+x.2.2.2) + (x.1*t+x.2.1)^2/4 := by
  have h₂ := nonzero_two hp
  have h₃ := nonzero_three hp
  have h₄ : (4 : ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2*2 by ring]; exact mul_ne_zero h₂ h₂
  have h₁₂ : (12 : ZMod p) ≠ 0 := by rw [show (12:ZMod p) = 3*4 by ring]; exact mul_ne_zero h₃ h₄
  dsimp [cubic, base, mark]
  field_simp
  ring

def locate (c : Pair p) (z : Pair p) : E c :=
  if h : (short c).Nonsingular z.1 z.2 then Affine.Point.some _ _ h else 0

abbrev Incidence (p : ℕ) [Fact p.Prime] := Σ c : Pair p, E c × E c
def readLabel (x : Residue p) : Incidence p :=
  ⟨base x, locate (base x) (mark x x.2.2.1), locate (base x) (mark x x.2.2.2)⟩

def incidence (p : ℕ) [Fact p.Prime] (k : ℕ) : Finset (Incidence p) :=
  (stratum p k).sigma (choices k)

def test (p : ℕ) [Fact p.Prime] (k : ℕ) : Finset (Residue p) :=
  univ.filter fun x => readLabel x ∈ incidence p k

/-- Three distinct roots, with two distinct nonzero classes modulo twice the group. -/
def splitGood (p : ℕ) [Fact p.Prime] := test p 3
/-- Rootless cubic, restricted to pairs of distinct abscissas. -/
def irredGood (p : ℕ) [Fact p.Prime] := test p 0

def chord (P Q : Pair p) : Residue p :=
  let m := (P.2 - Q.2)/(P.1-Q.1)
  let a := 2*m
  let t := a^2/12
  (a, 2*P.2-a*(P.1-t), P.1-t, Q.1-t)

lemma recover (hp : 101 ≤ p) (c P Q : Pair p)
    (hP : P.2^2 = cubic c P.1) (hQ : Q.2^2 = cubic c Q.1) (hx : P.1 ≠ Q.1) :
    base (chord P Q) = c ∧
    mark (chord P Q) (chord P Q).2.2.1 = P ∧
    mark (chord P Q) (chord P Q).2.2.2 = Q := by
  let m := (P.2-Q.2)/(P.1-Q.1)
  let a := 2*m
  let t := a^2/12
  let x := chord P Q
  have hm : m * (P.1-Q.1) = P.2-Q.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have h₂ := nonzero_two hp
  have hr : mark x x.2.2.1 = P := by
    apply Prod.ext
    · exact sub_add_cancel _ _
    · change (a*(P.1-t)+(2*P.2-a*(P.1-t)))/2 = P.2
      rw [div_eq_iff h₂]
      ring
  have hs : mark x x.2.2.2 = Q := by
    apply Prod.ext
    · exact sub_add_cancel _ _
    · change (2*m*(Q.1-t)+(2*P.2-2*m*(P.1-t)))/2 = Q.2
      rw [div_eq_iff h₂]
      linear_combination -2*hm
  refine ⟨?_,hr,hs⟩
  change base x = c
  unfold base
  rw [hr,hs,show x.1/2 = m by change 2*m/2=m; exact mul_div_cancel_left₀ _ h₂]
  unfold cubic at hP hQ
  have hu : m*(P.2+Q.2)-(P.1^2+P.1*Q.1+Q.1^2) = c.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (P.2+Q.2)*hm + hP - hQ
  dsimp only
  rw [hu]
  exact Prod.ext rfl (by dsimp; linear_combination hP)

def xy {c : Pair p} (P : E c) : Pair p :=
  match P with
  | .zero => (0,0)
  | .some x y _ => (x,y)

def writeLabel (z : Incidence p) : Residue p := chord (xy z.2.1) (xy z.2.2)

theorem decode (hp : 101 ≤ p) {k : ℕ} (z : Incidence p) (hz : z ∈ incidence p k) :
    readLabel (writeLabel z) = z := by
  obtain ⟨c,P,Q⟩ := z
  obtain ⟨hp0,hq0,hd,hn⟩ := chosen_separated (mem_sigma.mp hz).2
  rcases P with _ | ⟨x,y,hP⟩
  · exact (hp0 rfl).elim
  rcases Q with _ | ⟨x',y',hQ⟩
  · exact (hq0 rfl).elim
  have hx : x ≠ x' := by
    intro h
    exact (Affine.Point.X_eq_iff (h₁ := hP) (h₂ := hQ) |>.mp h).elim hd hn
  have ep : y^2 = cubic c x := by
    simpa [Affine.equation_iff, short, cubic] using hP.1
  have eq : y'^2 = cubic c x' := by
    simpa [Affine.equation_iff, short, cubic] using hQ.1
  obtain ⟨hb,hr,hs⟩ := recover hp c (x,y) (x',y') ep eq hx
  dsimp only [readLabel, writeLabel, xy]
  rw [hb,hr,hs]
  simp only [locate, dite_eq_left hP, dite_eq_left hQ]

lemma countTest (hp : 101 ≤ p) (k : ℕ) :
    ∑ c ∈ stratum p k, (choices k c).card ≤ (test p k).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn writeLabel
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, by rw [decode hp z hz]; exact hz⟩
  · intro z hz w hw eq
    exact (decode hp z hz).symm.trans ((congrArg readLabel eq).trans (decode hp w hw))


theorem secondMoment (hp : 101 ≤ p) (k : ℕ) :
    (stratum p k).card * p^2 ≤ ∑ c ∈ stratum p k, (affine c).card^2 := by
  have h (n : ℕ) : 2*p*n ≤ n^2 + p^2 := by
    zify
    nlinarith [sq_nonneg ((p : ℤ)-n)]
  have hs := sum_le_sum (s := stratum p k) (fun c _ => h (affine c).card)
  rw [← mul_sum,meanAffine (by omega), sum_add_distrib, sum_const, smul_eq_mul] at hs
  nlinarith

/-- At least 1/32 of all ordered residue labels pass the split spanning test. -/
theorem splitDensity (hp : 101 ≤ p) : p^4 ≤ 32 * (splitGood p).card := by
  have ht : p^2 ≤ 8 * (stratum p 3).card := by nlinarith [manySplit p]
  have hs (c : Pair p) (hc : c ∈ stratum p 3) : (affine c).card^2 ≤ 4*(choices 3 c).card := by
    have h := inStratum.mp hc
    have e := split_choices hp h
    rw [countE hp (.inl h)] at e
    exact (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans e
  have hsum := sum_le_sum hs
  rw [← mul_sum] at hsum
  unfold splitGood
  nlinarith [Nat.mul_le_mul_right (p^2) ht, secondMoment hp 3, countTest hp 3]

/-- At least 1/6 of the ordered residues give a rootless cubic and distinct marks. -/
theorem irredDensity (hp : 101 ≤ p) : p^4 ≤ 6 * (irredGood p).card := by
  have ht : p^2 ≤ 4 * (stratum p 0).card := by nlinarith [manySplit p, manyIrred p]
  have hs (c : Pair p) (hc : c ∈ stratum p 0) : (affine c).card^2 ≤
      (choices 0 c).card + 4*((affine c).card+1) := by
    have h := irred_choices c
    rw [countE hp (.inr (inStratum.mp hc))] at h
    exact (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans h
  have hsum := sum_le_sum hs
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, meanAffine (by omega),
    sum_const, smul_eq_mul] at hsum
  have he : 12 * (p+1) ≤ p^2 := by nlinarith
  unfold irredGood
  nlinarith [Nat.mul_le_mul_right (p^2) ht, secondMoment hp 0, countTest hp 0,
    Nat.mul_le_mul_left (stratum p 0).card he]

#print axioms splitDensity
#print axioms irredDensity
end TwoMarked.Witness
