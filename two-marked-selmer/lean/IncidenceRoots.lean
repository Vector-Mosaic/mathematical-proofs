import PackingGrowth
import Mathlib.Data.ZMod.Basic

/-! # Square roots modulo an arbitrary positive integer

Fix one root a. A second root x determines g = gcd(n,x-a).
Then h = n/g divides x+a. The overlap gcd(g,h) divides 2a
and its square divides n, so squarefreeness forces the overlap
to divide 2. Hence g determines 2x modulo n. The bit specifying
which half of the interval contains x recovers x itself.
-/

namespace TwoMarked.Incidence.Roots

variable {n : ℕ} [NeZero n] {d : ℤ}

private abbrev Root (n : ℕ) (d : ℤ) := {r : ZMod n // r^2 = (d : ZMod n)}

private theorem divides (a : Root n d) :
    (n:ℤ) ∣ (a.val.val:ℤ)^2 - d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val,
    a.property, sub_self]

/-- If e² divides the modulus, then e and any root are relatively prime. -/
private theorem coprime_root (hd : Squarefree d.natAbs) (a : Root n d)
    {e : ℕ} (he : e*e ∣ n) : Nat.Coprime e a.val.val := by
  let z := e.gcd a.val.val
  have hz : z*z ∣ n := (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).trans he
  have hsq : ((z*z:ℕ):ℤ) ∣ (a.val.val:ℤ)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  have h := dvd_sub hsq ((Int.natCast_dvd_natCast.mpr hz).trans (divides a))
  rw [sub_sub_cancel] at h
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.isUnit_iff.mp (hd z (Int.natCast_dvd.mp h)))

private def part (a x : Root n d) : ℕ :=
  Int.gcd n ((x.val.val:ℤ) - a.val.val)

omit [NeZero n] in
private theorem part_dvd (a x : Root n d) : part a x ∣ n :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)

omit [NeZero n] in
private theorem part_sub (a x : Root n d) :
    (part a x:ℤ) ∣ (x.val.val:ℤ) - a.val.val :=
  Int.gcd_dvd_right _ _

private theorem complementary (a x : Root n d) :
    ((n / part a x:ℕ):ℤ) ∣ (x.val.val:ℤ) + a.val.val := by
  have hf : (n:ℤ) ∣ ((x.val.val:ℤ) - a.val.val)*((x.val.val:ℤ) + a.val.val) := by
    rw [mul_comm,← sq_sub_sq]
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (divides x) (divides a)
  have hg : (part a x:ℤ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Int.gcd_ne_zero_left (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  apply Int.dvd_of_mul_dvd_mul_left hg
  rw [← Nat.cast_mul,Nat.mul_div_cancel' (part_dvd a x)]
  unfold part
  rw [Int.gcd_eq_gcd_ab,add_mul]
  refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ?_
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left hf _

private theorem overlap (hd : Squarefree d.natAbs) (a x : Root n d) :
    (part a x).gcd (n / part a x) ∣ 2 := by
  let e := (part a x).gcd (n / part a x)
  have hl : e ∣ part a x := Nat.gcd_dvd_left _ _
  have hr : e ∣ n / part a x := Nat.gcd_dvd_right _ _
  have he : e*e ∣ n := by
    simpa only [Nat.mul_div_cancel' (part_dvd a x)] using Nat.mul_dvd_mul hl hr
  apply (coprime_root hd a he).dvd_of_dvd_mul_right
  have h := dvd_sub ((Int.natCast_dvd_natCast.mpr hr).trans (complementary a x))
    ((Int.natCast_dvd_natCast.mpr hl).trans (part_sub a x))
  apply Int.natCast_dvd_natCast.mp
  rw [show ((2*a.val.val:ℕ):ℤ) = ((x.val.val:ℤ) + a.val.val) -
    ((x.val.val:ℤ) - a.val.val) by push_cast; ring]
  exact h

private theorem double_eq (hd : Squarefree d.natAbs) (a x y : Root n d)
    (he : part a x = part a y) : (2:ZMod n)*x.val = 2*y.val := by
  have h₁ := part_sub a y
  have h₂ := complementary a y
  rw [← he] at h₁ h₂
  have h := dvd_sub (part_sub a x) h₁
  have h' := dvd_sub (complementary a x) h₂
  rw [sub_sub_sub_cancel_right] at h
  rw [add_sub_add_right_eq_sub] at h'
  have hl := Nat.lcm_dvd (Int.natCast_dvd.mp h) (Int.natCast_dvd.mp h')
  have hh := Nat.mul_dvd_mul (overlap hd a x) hl
  rw [Nat.gcd_mul_lcm,Nat.mul_div_cancel' (part_dvd a x)] at hh
  have hdv : (n:ℤ) ∣ 2 * ((x.val.val:ℤ)-y.val.val) := by
    rw [Int.natCast_dvd,Int.natAbs_mul]
    exact hh
  simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast,
    ZMod.natCast_zmod_val, mul_sub,sub_eq_zero] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdv

private def code (a x : Root n d) : ↥n.divisors × Fin 2 :=
  (⟨part a x,Nat.mem_divisors.mpr ⟨part_dvd a x,NeZero.ne n⟩⟩,
    ⟨2*x.val.val/n,(Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
      (Nat.mul_lt_mul_of_pos_left x.val.val_lt (by decide))⟩)

private theorem injective (hd : Squarefree d.natAbs) (a : Root n d) :
    Function.Injective (code a) := by
  intro x y h
  have he : part a x = part a y := congrArg (fun t => t.1.val) h
  have hq : 2*x.val.val/n = 2*y.val.val/n := congrArg (fun t => t.2.val) h
  have hr : 2*x.val.val%n = 2*y.val.val%n := by
    rw [← ZMod.natCast_eq_natCast_iff']
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using
      double_eq hd a x y he
  apply Subtype.ext
  apply ZMod.val_injective n
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact (Nat.mod_add_div _ _).symm.trans (by rw [hr,hq,Nat.mod_add_div])

/-- One divisor and one bit suffice, even at the prime 2. -/
theorem divisor_count (n : ℕ) [NeZero n] (d : ℤ) (hd : Squarefree d.natAbs) :
    Nat.card {r : ZMod n // r^2 = (d : ZMod n)} ≤ n.divisors.card * 2 := by
  cases isEmpty_or_nonempty (Root n d) with
  | inl h =>
    change Nat.card (Root n d) ≤ _
    simp
  | inr h =>
    obtain ⟨a⟩ := h
    have h := Nat.card_le_card_of_injective _ (injective hd a)
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α := ↥n.divisors),
      Fintype.card_coe] at h
    exact h

theorem count {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n], ∀ d : ℤ, Squarefree d.natAbs →
      (Nat.card {r : ZMod n // r^2 = (d : ZMod n)} : ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨C,hc,h⟩ := Packing.divisor_growth 1 hε
  refine ⟨C*2,by positivity,?_⟩
  intro n _ d hd
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (divisor_count n d hd)
  have h' := h n (NeZero.pos n)
  rw [pow_one] at h'
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  rw [mul_right_comm C]
  exact ht.trans (mul_le_mul_of_nonneg_right h' (by positivity))

end TwoMarked.Incidence.Roots

#print axioms TwoMarked.Incidence.Roots.count
