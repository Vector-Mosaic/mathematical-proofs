module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Fermat's square-area descent

A right triangle with positive integral sides and square area would lead to
a smaller such triangle. Allowing a rational square in the statement makes
the property invariant under division by the common divisor of the legs.
The rational equation used for the isogeny chain supplies such a triangle
unless x² = 1.
-/

namespace PrimeTwists

private structure SquareTriangle (a b c : ℤ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  triple : PythagoreanTriple a b c
  area : ∃ d : ℚ, (a : ℚ) * b = 2 * d ^ 2

namespace SquareTriangle

variable {a b c : ℤ}

/-- Divide the three sides by the gcd and put the odd leg first. -/
private theorem primitive (h : SquareTriangle a b c) :
    ∃ A B C : ℤ, SquareTriangle A B C ∧ Int.gcd A B = 1 ∧ A % 2 = 1 ∧ C ≤ c := by
  have hg : 0 < Int.gcd a b := Nat.pos_of_ne_zero fun h0 =>
    h.ha.ne' (Int.gcd_eq_zero_iff.mp h0).1
  let k : ℤ := Int.gcd a b
  have hk : 0 < k := Nat.cast_pos.mpr hg
  let A := a / k
  let B := b / k
  let C := c / k
  have ha : k * A = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb : k * B = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hc : k * C = c := Int.mul_ediv_cancel' h.triple.gcd_dvd
  have hC : 0 < C := pos_of_mul_pos_right (hc.symm ▸ h.hc : 0 < k * C) hk.le
  have hle : C ≤ c := by nlinarith [show 1 ≤ k from hk]
  have hcp : Int.gcd A B = 1 := Int.gcd_div_gcd_div_gcd hg
  have ht : SquareTriangle A B C := by
    refine ⟨pos_of_mul_pos_right (ha.symm ▸ h.ha : 0 < k * A) hk.le,
      pos_of_mul_pos_right (hb.symm ▸ h.hb : 0 < k * B) hk.le, hC, h.triple.normalize, ?_⟩
    obtain ⟨d, hd⟩ := h.area
    refine ⟨d / k, ?_⟩
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [← ha, ← hb, Int.cast_mul, Int.cast_mul] at hd
    field_simp
    linear_combination hd
  rcases ht.triple.even_odd_of_coprime hcp with hv | hv
  · obtain ⟨d, hd⟩ := ht.area
    exact ⟨B, A, C, ⟨ht.hb, ht.ha, ht.hc, ht.triple.symm, d, (mul_comm _ _).trans hd⟩,
      (Int.gcd_comm _ _).trans hcp, hv.2, hle⟩
  · exact ⟨A, B, C, ht, hcp, hv.1, hle⟩

private theorem positive_square_factor {d : ℤ} (ha : 0 < a)
    (hcp : Int.gcd a b = 1) (he : a * b = d ^ 2) :
    ∃ u : ℤ, 0 < u ∧ a = u ^ 2 := by
  obtain ⟨u, hu | hu⟩ := Int.sq_of_gcd_eq_one hcp he
  · refine ⟨|u|, abs_pos.mpr ?_, by rwa [sq_abs]⟩
    rintro rfl
    simp [hu] at ha
  · linarith [sq_nonneg u]

/-- Write the legs as A = u² - v² and B = 2uv. The three positive factors
A, u, v of the area are pairwise coprime, so all three are squares.
Parametrize (√A, v, u) in turn to get the legs of the smaller triangle. -/
private theorem descend (h : SquareTriangle a b c)
    (hcp : Int.gcd a b = 1) (hodd : a % 2 = 1) :
    ∃ m n r : ℤ, SquareTriangle m n r ∧ r < c := by
  obtain ⟨u, v, ha, hb, hc, huv, _, hu0⟩ :=
    h.triple.coprime_classification' hcp hodd h.hc
  have hprod : 0 < 2 * u * v := hb ▸ h.hb
  have hv : 0 < v := pos_of_mul_pos_right hprod (by positivity)
  have hu : 0 < u := by linarith [pos_of_mul_pos_left hprod hv.le]
  have hcop : IsCoprime a (u * v) := by
    rw [hb, mul_assoc] at hcp
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcp).of_mul_right_right
  have hs : IsSquare (a * (u * v)) := by
    obtain ⟨d, hd⟩ := h.area
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨d, ?_⟩
    rw [hb] at hd
    push_cast at hd ⊢
    linarith
  obtain ⟨d, hd⟩ := hs
  rw [← sq] at hd
  obtain ⟨t, ht, hat⟩ := positive_square_factor h.ha
    (Int.isCoprime_iff_gcd_eq_one.mp hcop) hd
  obtain ⟨e, _, he⟩ := positive_square_factor (mul_pos hu hv)
    (Int.isCoprime_iff_gcd_eq_one.mp hcop.symm) ((mul_comm _ _).trans hd)
  obtain ⟨r, hr, hur⟩ := positive_square_factor hu huv he
  obtain ⟨s, _, hvs⟩ := positive_square_factor hv ((Int.gcd_comm _ _).trans huv)
    ((mul_comm _ _).trans he)
  have htodd : t % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
    · rw [hat, sq, Int.mul_emod, ht0] at hodd
      contradiction
    · exact ht1
  have htv : Int.gcd t v = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    apply IsCoprime.of_mul_left_left (y := t)
    rw [← sq, ← hat]
    exact hcop.of_mul_right_right
  have htri : PythagoreanTriple t v u := by
    unfold PythagoreanTriple
    linear_combination ha - hat
  obtain ⟨m, n, _, hv', hu', _, _, hm0⟩ :=
    htri.coprime_classification' htv htodd hu
  have hmn : 0 < 2 * m * n := hv' ▸ hv
  have hn : 0 < n := pos_of_mul_pos_right hmn (by positivity)
  have hm : 0 < m := by linarith [pos_of_mul_pos_left hmn hn.le]
  refine ⟨m, n, r, ⟨hm, hn, hr, ?_, (s : ℚ) / 2, ?_⟩, ?_⟩
  · unfold PythagoreanTriple
    linear_combination hur - hu'
  · have heq : (s : ℚ) ^ 2 = 2 * m * n := by exact_mod_cast hvs.symm.trans hv'
    rw [div_pow, heq]
    ring
  · have hru : r ≤ u := hur.symm ▸ Int.le_self_sq r
    exact hru.trans_lt (hc.symm ▸ (Int.le_self_sq u).trans_lt
      (lt_add_of_pos_right _ (sq_pos_of_ne_zero hv.ne')))

private theorem impossible (h : SquareTriangle a b c) : False := by
  induction c using (measure Int.natAbs).wf.induction generalizing a b with
  | h c ih =>
    obtain ⟨A, B, C, t, hcop, hodd, hle⟩ := h.primitive
    obtain ⟨m, n, r, t', hlt⟩ := t.descend hcop hodd
    have hr := t'.hc
    have hrc : r.natAbs < c.natAbs := by omega
    exact ih r hrc t'

end SquareTriangle

/-- A square area is impossible for a nondegenerate integral right triangle,
even allowing a rational square root. -/
theorem fermat_right_triangle {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : PythagoreanTriple a b c) (d : ℚ) : (a : ℚ) * b ≠ 2 * d ^ 2 :=
  fun hd => SquareTriangle.impossible ⟨ha, hb, hc, h, d, hd⟩

/-- For y = p/q, the triangle with legs p⁴ - q⁴ and 2p²q² has hypotenuse
p⁴ + q⁴. A nonzero rational square y⁴ - 1 would make its area square. -/
theorem fermat_fourth_difference (y z : ℚ) (h : y ^ 4 - 1 = z ^ 2) : z = 0 := by
  by_contra hz
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg z]
  let p := y.num
  let q : ℤ := y.den
  have hp : p ≠ 0 := Rat.num_ne_zero.mpr hy
  have hq : 0 < q := Nat.cast_pos.mpr y.den_pos
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpq : (p : ℚ) = y * q := by
    apply (div_eq_iff hq').mp
    simpa [p, q] using Rat.num_div_den y
  have he : ((p ^ 4 - q ^ 4 : ℤ) : ℚ) = (z * (q : ℚ) ^ 2) ^ 2 := by
    push_cast
    rw [hpq]
    linear_combination (q : ℚ) ^ 4 * h
  have ha : 0 < p ^ 4 - q ^ 4 := by
    apply (Int.cast_pos (R := ℚ)).mp
    rw [he]
    exact sq_pos_of_ne_zero (mul_ne_zero hz (pow_ne_zero _ hq'))
  have ht : PythagoreanTriple (p ^ 4 - q ^ 4) (2 * p ^ 2 * q ^ 2) (p ^ 4 + q ^ 4) := by
    unfold PythagoreanTriple
    ring
  apply fermat_right_triangle ha (by positivity) (by positivity) ht (z * (q : ℚ) ^ 2 * p * q)
  rw [he]
  push_cast
  ring

/-- The rational equation at the end of the isogeny chain is trivial. -/
theorem fermat_descent (x y : ℚ) (hx : x ≠ 0)
    (hy : y ^ 2 = (x ^ 2 + 1) / (2 * x)) : x ^ 2 = 1 := by
  have h4 : y ^ 4 - 1 = ((x ^ 2 - 1) / (2 * x)) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    field_simp
    ring
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (fermat_fourth_difference y _ h4)).resolve_right
    (mul_ne_zero two_ne_zero hx))

#print axioms fermat_right_triangle
#print axioms fermat_fourth_difference
#print axioms fermat_descent

end PrimeTwists
