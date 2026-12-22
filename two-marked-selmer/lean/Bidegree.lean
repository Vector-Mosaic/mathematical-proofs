import BidegreeTransfer

/-!
# Concrete bidegree projection and its finite dual

The two retained projective directions are (1,x), (1,y). This chart covers
every balanced flag at odd p since (0,1) has length one.  The coordinates
are the nine coefficients fᵢⱼ, in bidegrees i,j on this chart.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

abbrev Coord := Fin 3 × Fin 3
abbrev Form := Coord → ℤ

def powers (x : ℤ) : Fin 3 → ℤ := ![1, x, x^2]
def deriv (x : ℤ) : Fin 3 → ℤ := ![0, 1, 2*x]

def valVec (x y : ℤ) : Form := fun ij => powers x ij.1 * powers y ij.2
def dxVec (x y : ℤ) : Form := fun ij => deriv x ij.1 * powers y ij.2
def dyVec (x y : ℤ) : Form := fun ij => powers x ij.1 * deriv y ij.2

def pairing (a b : Form) : ℤ := ∑ i, a i * b i

/-- Value divisible by p² and both affine derivatives divisible by p. -/
def jet (p : ℕ) (x y : ℤ) (f : Form) : Prop :=
  (p:ℤ)^2 ∣ pairing f (valVec x y) ∧
  (p:ℤ) ∣ pairing f (dxVec x y) ∧
  (p:ℤ) ∣ pairing f (dyVec x y)

lemma jet_sub {f g : Form} {x y : ℤ} {p : ℕ} (hf : jet p x y f) (hg : jet p x y g) :
    jet p x y (f-g) := by
  have sub (a : Form) : pairing (f-g) a = pairing f a - pairing g a := by
    simp [pairing, sub_mul, sum_sub_distrib]
  exact ⟨by rw [sub]; exact dvd_sub hf.1 hg.1,
    by rw [sub]; exact dvd_sub hf.2.1 hg.2.1,
    by rw [sub]; exact dvd_sub hf.2.2 hg.2.2⟩

def linearVec (p : ℕ) (x y a b c : ℤ) : Form :=
  fun i => a * valVec x y i + (p : ℤ) * (b * dxVec x y i + c * dyVec x y i)

noncomputable def shortDual (p : ℕ) (x y : ℤ) (R : ℕ) : Finset Form :=
  (Fintype.piFinset (fun _ : Coord => Icc (-(R : ℤ)) R)).filter
    fun z => ∃ a b c : ℤ, reduce (p^2) z = reduce (p^2) (linearVec p x y a b c)

noncomputable def box (p : ℕ) (x y : ℤ) (U : ℕ) : Finset Form :=
  (Fintype.piFinset (fun _ : Coord => Icc (-(U : ℤ)) U)).filter (jet p x y)

variable {p : ℕ}

lemma mem_box {x y : ℤ} {f : Form} {U : ℕ} :
    f ∈ box p x y U ↔ (∀ i, |f i| ≤ (U:ℤ)) ∧ jet p x y f := by
  simp [box, abs_le, Fintype.mem_piFinset]

lemma mem_dual {x y : ℤ} {z : Form} {R : ℕ} :
    z ∈ shortDual p x y R ↔ (∀ i, |z i| ≤ (R:ℤ)) ∧
    ∃ a b c : ℤ, reduce (p^2) z = reduce (p^2) (linearVec p x y a b c) := by
  simp [shortDual, abs_le, Fintype.mem_piFinset]

lemma linear_annihilates {x y a b c : ℤ} {f : Form} (hf : jet p x y f) :
    dot (reduce (p^2) f) (reduce (p^2) (linearVec p x y a b c)) = 0 := by
  rw [dot_reduce, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have eq : pairing f (linearVec p x y a b c) = a * pairing f (valVec x y) +
      (p:ℤ)*(b*pairing f (dxVec x y) + c*pairing f (dyVec x y)) := by
    unfold pairing
    simp only [mul_sum, ← sum_add_distrib, linearVec]
    apply sum_congr rfl
    intro i _
    ring
  change ((↑(p^2) : ℤ) ∣ pairing f (linearVec p x y a b c))
  rw [eq, Nat.cast_pow]
  apply dvd_add (dvd_mul_of_dvd_right hf.1 a)
  rw [pow_two]
  exact mul_dvd_mul_left (p:ℤ) (dvd_add (dvd_mul_of_dvd_right hf.2.1 b)
    (dvd_mul_of_dvd_right hf.2.2 c))

variable [NeZero p]

abbrev Coeff (p : ℕ) := ZMod (p^2) × ZMod p × ZMod p

def dualVec (x y : ℤ) (u : Coeff p) : Residue Coord (p^2) :=
  reduce (p^2) (linearVec p x y u.1.val u.2.1.val u.2.2.val)

lemma mul_p_inj (b c : ZMod p)
    (h : (p : ZMod (p^2)) * b.val = (p : ZMod (p^2)) * c.val) : b = c := by
  have hbc : p * b.val = p * c.val := by
    have h1 : p * b.val < p^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left b.val_lt (NeZero.pos p)
    have h2 : p * c.val < p^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left c.val_lt (NeZero.pos p)
    have he := congrArg ZMod.val h
    simpa only [← Nat.cast_mul, ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using he
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hbc)

theorem dualVec_injective (x y : ℤ) :
    Function.Injective (dualVec (p:=p) x y) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have h0 : a = a' := by
    simpa [dualVec, reduce, linearVec, valVec, dxVec, dyVec, powers, deriv] using
      congrFun h (0,0)
  subst a'
  have h1 : b = b' := by
    apply mul_p_inj
    simpa [dualVec, reduce, linearVec, valVec, dxVec, dyVec, powers, deriv] using
      congrFun h (1,0)
  have h2 : c = c' := by
    apply mul_p_inj
    simpa [dualVec, reduce, linearVec, valVec, dxVec, dyVec, powers, deriv] using
      congrFun h (0,1)
  rw [h1,h2]

def dualResidues (p : ℕ) [NeZero p] (x y : ℤ) : Finset (Residue Coord (p^2)) :=
  Finset.univ.image (dualVec (p:=p) x y)

lemma card_dualResidues (x y : ℤ) : (dualResidues p x y).card = p^4 := by
  rw [dualResidues, card_image_of_injective _ (dualVec_injective x y), card_univ]
  simp only [Coeff, Fintype.card_prod, ZMod.card]
  ring


lemma short_of_difference (x y : ℤ) (R : ℕ) (v : Form)
    (hv : ∀ i, |v i| ≤ (R:ℤ))
    (g : Residue Coord (p^2)) (hg : g ∈ dualResidues p x y)
    (g' : Residue Coord (p^2)) (hg' : g' ∈ dualResidues p x y)
    (h : reduce (p^2) v = g - g') : v ∈ shortDual p x y R := by
  obtain ⟨⟨a,b,c⟩,_,rfl⟩ := mem_image.mp hg
  obtain ⟨⟨a',b',c'⟩,_,rfl⟩ := mem_image.mp hg'
  apply mem_dual.mpr
  refine ⟨hv, (a.val:ℤ)-a'.val, (b.val:ℤ)-b'.val, (c.val:ℤ)-c'.val, ?_⟩
  rw [h, dualVec, dualVec, ← reduce_sub]
  apply congrArg (reduce (p^2))
  funext i
  simp only [Pi.sub_apply, linearVec]
  ring

/-- Direct finite transference at any compatible pair of scales. -/
theorem box_to_short (x y : ℤ) {U R : ℕ} (hu : 2 * U < p^2) (hs : 54 * U * R ≤ p^2) :
    (box p x y U).card * (p^4 * (R+1)^9) ≤ (shortDual p x y R).card * (4 * p^18) := by
  have dim : Fintype.card Coord = 9 := by decide
  have h := box_bound (box p x y U) (dualResidues p x y) (shortDual p x y R)
    (fun _ h => (mem_box.mp h).1)
    (fun _ hf g hg => by
      obtain ⟨a,_,rfl⟩ := mem_image.mp hg
      exact linear_annihilates (mem_box.mp hf).2)
    (short_of_difference x y R) hu (by simpa only [dim] using hs)
  simpa only [dim, card_dualResidues, ← pow_mul] using h

/-- The dual radius keeps the associated 4 × 4 matrix inside
Frobenius radius p * √p / 100. -/
def dualRadius (p : ℕ) : ℕ := p * (p.sqrt + 1) / 1000

theorem critical (hp : 2 ≤ p) (x y : ℤ) :
    (box p x y p.sqrt).card ≤
      (shortDual p x y (dualRadius p)).card * (4 * 1000^9) * (p.sqrt + 1) := by
  have hp' := NeZero.pos p
  have hh := Nat.sqrt_le p
  have hlt := Nat.lt_succ_sqrt p
  have hup : p.sqrt < p := Nat.sqrt_lt.mpr (by nlinarith)
  have hscale : 54 * p.sqrt * dualRadius p ≤ p^2 := by
    have hd : 1000 * dualRadius p ≤ p * (p.sqrt + 1) := Nat.mul_div_le _ _
    have ht : p.sqrt * (p.sqrt + 1) ≤ 2 * p := by nlinarith
    have hm := Nat.mul_le_mul_left (54 * p.sqrt) hd
    have hn := Nat.mul_le_mul_left (54*p) ht
    nlinarith
  have hb := box_to_short x y (by nlinarith : 2 * p.sqrt < p^2) hscale
  have hm : p * (p.sqrt + 1) ≤ 1000 * (dualRadius p + 1) :=
    (Nat.lt_mul_div_succ _ (by decide : 0 < 1000)).le
  have hpow : p^5 ≤ (p.sqrt + 1)^10 := by
    rw [show 10 = 2 * 5 by decide, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) 5
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^13 * (p.sqrt+1)^9 by positivity)
  calc
    _ = (box p x y p.sqrt).card * (p^4 * (p * (p.sqrt + 1))^9) := by ring
    _ ≤ (box p x y p.sqrt).card * (p^4 * (1000 * (dualRadius p + 1))^9) := by
      gcongr
    _ = (box p x y p.sqrt).card * (p^4 * (dualRadius p + 1)^9) * 1000^9 := by ring
    _ ≤ (shortDual p x y (dualRadius p)).card * (4 * p^18) * 1000^9 :=
      Nat.mul_le_mul_right _ hb
    _ = (shortDual p x y (dualRadius p)).card * (4 * 1000^9) * p^13 * p^5 := by ring
    _ ≤ (shortDual p x y (dualRadius p)).card * (4 * 1000^9) * p^13 * (p.sqrt + 1)^10 :=
      Nat.mul_le_mul_left _ hpow
    _ = _ := by ring


private lemma cell_width {a b : ℤ} (s : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a.toNat / (s+1) = b.toNat / (s+1)) : |a-b| ≤ (s:ℤ) := by
  have hlo := Nat.mul_div_le a.toNat (s+1)
  have hhi := Nat.lt_mul_div_succ a.toNat (Nat.succ_pos s)
  rw [he] at hlo hhi
  have hlo' := Nat.mul_div_le b.toNat (s+1)
  have hhi' := Nat.lt_mul_div_succ b.toNat (Nat.succ_pos s)
  rw [mul_add, mul_one] at hhi hhi'
  simp only [Nat.succ_eq_add_one] at hhi hhi'
  apply abs_le.mpr
  omega

omit [NeZero p] in
/-- In a translated coefficient box, put points in cells of integer side
s+1. Differences in a given cell land in the centered box of radius s. -/
theorem tile (x y : ℤ) (U s : ℕ) (a : Form) (A : Finset Form)
    (ha : ∀ f ∈ A, (∀ i, |f i - a i| ≤ (U:ℤ)) ∧ jet p x y f) :
    A.card ≤ (box p x y s).card * (2*U/(s+1)+1)^9 := by
  let k : Form → Coord → ℕ := fun f i => (f i - a i + (U:ℤ)).toNat / (s+1)
  let C := Fintype.piFinset fun _ : Coord => range (2*U/(s+1)+1)
  have hC : C.card = (2*U/(s+1)+1)^9 := by simp [C, Fintype.card_piFinset, Coord]
  rw [← hC]
  apply card_le_mul_card_image_of_maps_to (f := k)
  · intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    have hx := abs_le.mp ((ha _ hf).1 i)
    omega
  · intro b _
    by_cases hb : ∃ z ∈ A, k z = b
    · obtain ⟨z,hz,rfl⟩ := hb
      apply card_le_card_of_injOn (fun f => f - z)
      · intro f hf
        obtain ⟨hf', he⟩ := mem_filter.mp hf
        apply mem_box.mpr
        refine ⟨?_, jet_sub (ha f hf').2 (ha z hz).2⟩
        intro i
        have h₁ := abs_le.mp ((ha _ hf').1 i)
        have h₂ := abs_le.mp ((ha _ hz).1 i)
        have h := cell_width (a := f i - a i + (U:ℤ)) (b := z i - a i + (U:ℤ))
          s (by omega) (by omega) (congrFun he i)
        simpa only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, Pi.sub_apply] using h
      · exact fun _ _ _ _ e => sub_left_inj.mp e
    · have hzero : (A.filter fun z => k z = b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun x hx => hb ⟨x, mem_filter.mp hx⟩
      rw [hzero, card_empty]
      exact Nat.zero_le _

/-- A per-flag bound on a translated box. All dependence on the flag
occurs through the short dual at a single scale. -/
theorem per_flag (hp : 2 ≤ p) (x y : ℤ) (U : ℕ) (a : Form) (A : Finset Form)
    (ha : ∀ f ∈ A, (∀ i, |f i - a i| ≤ (U:ℤ)) ∧ jet p x y f) :
    A.card * p^4 ≤ (shortDual p x y (dualRadius p)).card *
      (4 * 1000^9) * (2 * U + (p.sqrt + 1))^9 := by
  let s := p.sqrt + 1
  let n := 2*U/s+1
  have hn : n * s ≤ 2 * U + s := by
    dsimp [n]
    rw [add_mul, one_mul, mul_comm _ s]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hp4 : p^4 ≤ s^8 := by
    rw [show 8 = 2 * 4 by decide, pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_two]
    exact (Nat.lt_succ_sqrt p).le
  let D := (shortDual p x y (dualRadius p)).card
  calc
    _ ≤ (box p x y p.sqrt).card * n^9 * s^8 :=
      Nat.mul_le_mul (tile x y U p.sqrt a A ha) hp4
    _ ≤ D * (4 * 1000^9) * s * n^9 * s^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (critical hp x y))
    _ = D * (4 * 1000^9) * (n*s)^9 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 9)


/-- Reduction to a short dual count. The sum is
over an arbitrary finite list of lifted flags, so balance and normalization
of lifts are needed only to establish that input. -/
theorem projection_bound {α : Type} (P : Finset α) (x y : α → ℤ)
    (hp : 2 ≤ p) (U : ℕ) (a : α → Form) (A : α → Finset Form)
    (ha : ∀ j ∈ P, ∀ f ∈ A j, (∀ i, |f i - a j i| ≤ (U:ℤ)) ∧ jet p (x j) (y j) f)
    (C : ℕ) (hD : ∑ j ∈ P, (shortDual p (x j) (y j) (dualRadius p)).card ≤ C * p^2) :
    (∑ j ∈ P, (A j).card) * p^2 ≤ C * (4 * 4000^9) * (U^9 + p^4 * p.sqrt) := by
  have hs : (2*U + (p.sqrt+1))^9 ≤ 4^9 * (U^9 + p^4*p.sqrt) := by
    have hs := Nat.sqrt_pos.mpr (NeZero.pos p)
    have he : p.sqrt^9 ≤ p^4*p.sqrt := by
      rw [show p.sqrt^9 = (p.sqrt*p.sqrt)^4*p.sqrt by ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sqrt_le p) 4)
    rcases le_total U p.sqrt with h|h
    · have h₁ : 2*U + (p.sqrt+1) ≤ 4*p.sqrt := by omega
      apply le_trans (Nat.pow_le_pow_left h₁ 9)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (he.trans (Nat.le_add_left _ _))
    · have h₁ : 2*U + (p.sqrt+1) ≤ 4*U := by omega
      apply le_trans (Nat.pow_le_pow_left h₁ 9)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hb := sum_le_sum (s := P) fun j hj =>
    per_flag hp (x j) (y j) U (a j) (A j) (ha j hj)
  simp only [← sum_mul] at hb
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos p) 2)
  calc
    _ = (∑ j ∈ P, (A j).card) * p^4 := by ring
    _ ≤ _ := hb
    _ ≤ C * p^2 * (4 * 1000^9) * (4^9 * (U^9 + p^4 * p.sqrt)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hD) hs
    _ = _ := by ring

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.box_to_short
#print axioms TwoMarked.Bidegree.projection_bound
