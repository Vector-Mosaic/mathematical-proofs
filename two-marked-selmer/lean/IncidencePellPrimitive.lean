import IncidencePellGap
import PackingGrowth
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
/-!
# Primitive solutions of a fixed nonzero norm

A primitive solution determines a square root of d modulo |n| by x/y.
In one orthant the coordinate sums of distinct points giving the same
root are separated by a factor of two. The count keeps the axes separate.
-/

noncomputable section
namespace TwoMarked.Incidence.Pell

abbrev Residue (d n : ℤ) := {r : ZMod n.natAbs // r^2 = (d : ZMod n.natAbs)}

theorem root_for {d n x y : ℤ} (h : x^2 - d*y^2 = n) (hc : IsCoprime x y) :
    ∃ r : Residue d n, (x : ZMod n.natAbs) = r.val*y := by
  have hn : (n : ZMod n.natAbs) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  have hu : IsUnit (y : ZMod n.natAbs) := by
    have hi : IsCoprime n y := by
      rw [← h,show x^2 - d*y^2 = x^2 + y*(-(d*y)) by ring]
      exact hc.pow_left.add_mul_left_left _
    have hm := hi.map (Int.castRingHom (ZMod n.natAbs))
    simpa only [Int.coe_castRingHom, hn, isCoprime_zero_left] using hm
  have he := congrArg (Int.castRingHom (ZMod n.natAbs)) h
  simp only [map_sub, map_pow, map_mul, Int.coe_castRingHom, hn, sub_eq_zero] at he
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  have hx : (x:ZMod n.natAbs) = (x*u)*y := by rw [mul_assoc,mul_comm u,hu',mul_one]
  refine ⟨⟨x*u,(hu.pow 2).mul_right_cancel ?_⟩,hx⟩
  rw [← mul_pow, ← hx,he]

theorem common_root {d n x y u v : ℤ} (r : Residue d n)
    (hx : (x : ZMod n.natAbs) = r.val*y) (hu : (u : ZMod n.natAbs) = r.val*v) :
    n ∣ x*u - d*y*v := by
  rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hx,hu]
  linear_combination (y:ZMod n.natAbs)*v*r.property

def size (z : ℤ × ℤ) := z.1.natAbs + z.2.natAbs

theorem size_pos {d n : ℤ} {z : ℤ × ℤ} (hn : n ≠ 0) (h : z.1^2 - d*z.2^2 = n) :
    size z ≠ 0 := by
  intro he
  unfold size at he
  rw [show z.1 = 0 by omega, show z.2 = 0 by omega] at h
  simp at h
  exact hn h.symm

def side (x : ℤ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

private lemma same_side {x u : ℤ} (h : side x = side u) :
    (x = 0 ↔ u = 0) ∧ |x| * |u| = x*u ∧ (|x| = |u| → x = u) := by
  unfold side at h
  split_ifs at h <;> first
    | contradiction
    | exact ⟨by omega,by rw [abs_of_neg (by omega : x < 0),
        abs_of_neg (by omega : u < 0),neg_mul_neg],
        by rw [abs_of_neg (by omega : x < 0),abs_of_neg (by omega : u < 0)]; omega⟩
    | exact ⟨by omega,by rw [abs_of_nonneg (by omega : 0 ≤ x),
        abs_of_nonneg (by omega : 0 ≤ u)],
        by rw [abs_of_nonneg (by omega : 0 ≤ x), abs_of_nonneg (by omega : 0 ≤ u)]; omega⟩

private lemma same_log {x y : ℕ} (hy : y ≠ 0) (h : Nat.log 2 x = Nat.log 2 y) : x < 2*y := by
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [h,pow_succ'] at he
  exact he.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hy))

private theorem one_per_cell {d n : ℤ} {z w : ℤ × ℤ} (hd : d ≠ 0) (hn : n ≠ 0)
    (hz : z.1^2-d*z.2^2 = n) (hw : w.1^2-d*w.2^2 = n)
    (hx : side z.1 = side w.1) (hy : side z.2 = side w.2)
    (hl : Nat.log 2 (size z) = Nat.log 2 (size w))
    (ht : n ∣ z.1*w.1 - d*z.2*w.2) : z = w := by
  obtain ⟨ha,hb,hc⟩ := same_side hx
  obtain ⟨_,he,hf⟩ := same_side hy
  have h₁ := same_log (size_pos hn hw) hl
  have h₂ := same_log (size_pos hn hz) hl.symm
  unfold size at h₁ h₂
  have hz' : |z.1|^2 - d*|z.2|^2 = n := by rwa [sq_abs,sq_abs]
  have hw' : |w.1|^2 - d*|w.2|^2 = n := by rwa [sq_abs,sq_abs]
  obtain ⟨hx',hy'⟩ := gap hd hn (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    hz' hw' (by simpa using ha) (by rw [hb,mul_assoc,he,← mul_assoc]; exact ht)
    (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs] using
      (Int.ofNat_lt.mpr h₁))
    (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs] using
      (Int.ofNat_lt.mpr h₂))
  exact Prod.ext (hc hx') (hf hy')

theorem primitive {d n : ℤ} (hd : d ≠ 0) (hn : n ≠ 0)
    (m : ℕ) (S : Finset (ℤ × ℤ))
    (hs : ∀ z ∈ S, size z < 2^m ∧ IsCoprime z.1 z.2 ∧ z.1^2-d*z.2^2 = n) :
    S.card ≤ 9*m*Nat.card (Residue d n) := by
  let : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  have hr (z : ↥S) := root_for (hs z z.property).2.2 (hs z z.property).2.1
  let f (z : ↥S) : (Fin 3 × Fin 3 × Fin m) × Residue d n :=
    ((side z.val.1, side z.val.2,
      ⟨Nat.log 2 (size z), Nat.log_lt_of_lt_pow
        (size_pos hn (hs z z.property).2.2) (hs z z.property).1⟩),
      (hr z).choose)
  have hfi : Function.Injective f := by
    intro z w he
    simp only [f,Prod.mk.injEq, Fin.mk.injEq] at he
    refine Subtype.ext (one_per_cell hd hn (hs z z.property).2.2 (hs w w.property).2.2
      he.1.1 he.1.2.1 he.1.2.2 ?_)
    exact common_root _ (hr z).choose_spec (by rw [he.2]; exact (hr w).choose_spec)
  have hcard := Nat.card_le_card_of_injective f hfi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,
    Nat.card_eq_fintype_card,Fintype.card_coe,← mul_assoc] at hcard
  exact hcard

end TwoMarked.Incidence.Pell

