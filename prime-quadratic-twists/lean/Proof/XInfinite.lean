import XBase

/-!
# An infinite-order criterion for the level-eleven genus sum

An even-order reduction would force any finite order of the original
point to be even. The halfway multiple is then a nonzero two-torsion
point with the genus action. Its sum with any conjugate of opposite
character descends to rational two-torsion, forcing that conjugate to
coincide with it. The halfway multiple itself is therefore rational.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Canonical
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

private theorem sign_on_two {A : Type} [AddCommGroup A] {T : A} (ht : (2 : ℕ) • T = 0)
    (u : ℤˣ) : (u : ℤ) • T = T := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_zsmul _
  · rw [Units.val_neg, Units.val_one, neg_one_zsmul]
    rw [two_nsmul] at ht
    exact (eq_neg_of_add_eq_zero_left ht).symm

private theorem zero_of_fixed_two (no_two : ∀ P : B.model.toAffine.Point, (2 : ℕ) • P = 0 → P = 0)
    {T : Tate.Points B.model} (ht : (2 : ℕ) • T = 0)
    (hf : ∀ g : GQ, Tate.act B.model g T = T) : T = 0 := by
  obtain ⟨P, rfl⟩ := Tate.rational_of_fixed B.model T hf
  have hP : (2 : ℕ) • P = 0 := by
    apply Tate.rational_injective B.model
    rw [map_nsmul, ht, map_zero]
  rw [no_two P hP, map_zero]

/-- For an element changing the relative sign, the sum with its conjugate
is a sign eigenvector for all Galois elements. On two-torsion the sign
is trivial, so this sum descends and must vanish. -/
private theorem zero_of_genus_two
    (no_two : ∀ P : B.model.toAffine.Point, (2 : ℕ) • P = 0 → P = 0)
    (qD : QuadraticAction D) (qd : QuadraticAction d)
    {T : Tate.Points B.model} (ht : (2 : ℕ) • T = 0)
    (he : ∀ g : GQ, qD.χ g = qd.χ g → Tate.act B.model g T = (qd.χ g : ℤ) • T) :
    T = 0 := by
  apply zero_of_fixed_two no_two ht
  intro g
  by_cases hg : qD.χ g = qd.χ g
  · rw [he g hg, sign_on_two ht]
  have hs : qD.χ g * qd.χ g = -1 := by
    rcases Int.units_eq_one_or (qD.χ g) with h | h <;>
      rcases Int.units_eq_one_or (qd.χ g) with h' | h' <;> simp_all only [one_mul, mul_one,
        not_true_eq_false]
  have h2 : (2 : ℕ) • (T + Tate.act B.model g T) = 0 := by
    rw [nsmul_add, ← map_nsmul, ht, map_zero, add_zero]
  have hsum : T + Tate.act B.model g T = 0 := by
    apply zero_of_fixed_two no_two h2
    intro u
    rcases Tate.biquadratic_eigen B qD qd T g hs he with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;>
      rw [h u, sign_on_two h2]
  rw [two_nsmul] at ht
  exact add_left_cancel (hsum.trans ht.symm)

private theorem order_even {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (f : A →+ G) (Y : A) (he : (6 : ℕ) • f Y = 0) (hne : (3 : ℕ) • f Y ≠ 0) :
    2 ∣ addOrderOf Y := by
  have ho : addOrderOf ((3 : ℕ) • f Y) = 2 :=
    addOrderOf_eq_prime (by rw [← mul_smul]; exact he) hne
  rw [← ho, addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm, ← map_nsmul,
    addOrderOf_nsmul_eq_zero, map_zero, smul_zero]

/-- A reduction killed by six and surviving multiplication by three
forces the genus sum to have infinite order. -/
theorem infinite_order (S : Sheet E (-3) 13) (X : Images) (hs : FrobeniusAt E X)
    {p : ℕ} [Fact p.Prime] (s : Fibre E p)
    (he : (6 : ℕ) • s.red (S.value X) = 0) (hne : (3 : ℕ) • s.red (S.value X) ≠ 0)
    (no_two : ∀ P : E.model.toAffine.Point, (2 : ℕ) • P = 0 → P = 0) :
    addOrderOf (S.value X) = 0 := by
  obtain ⟨R, _⟩ := choose_reps E S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  let Y := Z.toClass (artin_at hs)
  have hy : S.value X = Y.point := (S.value_eq R X).trans Z.h
  obtain ⟨n, hn⟩ := order_even s.red (S.value X) he hne
  have ht : (2 : ℕ) • (n • S.value X) = 0 := by
    rw [← mul_smul, ← hn, addOrderOf_nsmul_eq_zero]
  have hzero : n • S.value X = 0 := by
    apply zero_of_genus_two no_two Y.qD Y.qd ht
    intro g hg
    rw [hy, map_nsmul, Y.eigen g hg, smul_comm]
  by_cases h : n = 0
  · rw [hn, h, mul_zero]
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero)
  omega

#print axioms infinite_order

end PrimeTwists.Marked11
