import ThreeFactors

namespace PrimeTwists.Congruent.Descent

private theorem square_cancel {x a : ℕ} (ha : 0 < a)
    (hs : IsSquare (x * a^2)) : IsSquare x := by
  rw [← Rat.isSquare_natCast_iff] at hs ⊢
  obtain ⟨t, h⟩ := hs
  push_cast at h
  refine ⟨t / (a : ℚ), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (by positivity), ← sq, h]

/-- Normalizing a non-primitive or equal-parity pair preserves the condition
because the area changes by a nonzero square. -/
private theorem rescale {p m n u v d : ℕ} (hd : 0 < d)
    (hr : area m n = area u v * d^2)
    (hs : IsSquare (p * area m n)) : IsSquare (p * area u v) := by
  rw [hr, ← mul_assoc] at hs
  exact square_cancel hd hs

/-- From `m-n = a²`, `m = b²`, `m+n = c²` construct the Pythagorean
triple `D = (c+a)/2`, `U = (c-a)/2`, `b`. We can take `b+D, U` for the
smaller pair. Its area is `n (b+D)²`. -/
private theorem descend_squares {p m n : ℕ} (hn : 0 < n) (hlt : n < m)
    (hop : m % 2 ≠ n % 2) (hs : IsSquare (p * area m n))
    (hf : IsSquare (m-n) ∧ IsSquare m ∧ IsSquare (m+n)) :
    ∃ x y : ℕ, x < m ∧ 0 < y ∧ y < x ∧ IsSquare (p * area x y) := by
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩⟩ := hf
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < a*a)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left (by omega : 0 < b*b)
  have hc0 : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < c*c)
  have hpn : IsSquare (p*n) := by
    have he : p * area m n = p * n * (a*b*c)^2 := by
      unfold area
      rw [ha, hc, hb]
      ring
    rw [he] at hs
    exact square_cancel (by positivity) hs
  have hac : a < c := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hao : a % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp
    (show Odd (a*a) by rw [← ha]; exact Nat.odd_iff.mpr (by omega))).1
  have hco : c % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp
    (show Odd (c*c) by rw [← hc]; exact Nat.odd_iff.mpr (by omega))).1
  let D := (c+a)/2
  let U := (c-a)/2
  have hU : 0 < U := by unfold U; omega
  have hDU : U < D := by unfold D U; omega
  have hsum : D+U = c := by unfold D U; omega
  have hsub : D = a+U := by unfold D U; omega
  have he₁ : a*a + n = b*b := by omega
  have he₂ : (a+U+U)*(a+U+U) = b*b + n := by rw [← hsub, hsum]; omega
  have htri : D^2 + U^2 = b^2 := by rw [hsub]; nlinarith only [he₁, he₂]
  have hn' : n = 2*D*U := by rw [hsub]; nlinarith only [he₁, he₂]
  have hDb : D < b := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith only [this, htri, Nat.mul_pos hU hU]
  have hbb : 2*b ≤ m := by
    rw [hb]
    exact Nat.mul_le_mul_right _ (by omega : 2 ≤ b)
  have hfactor : (b+D+U)*(b+D-U) = 2*D*(b+D) := by
    rw [← Nat.sq_sub_sq, Nat.sub_eq_of_eq_add (by nlinarith only [htri] :
      (b+D)^2 = 2*D*(b+D) + U^2)]
  have harea : area (b+D) U = n * (b+D)^2 := by
    unfold area
    rw [mul_assoc _ (b+D+U), hfactor, hn']
    ring
  refine ⟨b+D, U, by omega, hU, by omega, ?_⟩
  rw [harea, ← mul_assoc]
  exact hpn.mul (IsSquare.sq _)

/-- Fermat descent, including normalization, for the prime class 3 modulo 8. -/
theorem no_area {p : ℕ} (hp : p.Prime) (h3 : p % 8 = 3) (m n : ℕ)
    (hn : 0 < n) (hlt : n < m) : ¬ IsSquare (p * area m n) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    intro hs
    by_cases hc : m.Coprime n
    · by_cases hop : m % 2 = n % 2
      · let u := (m+n)/2
        let v := (m-n)/2
        have h₁ : m+n = 2*u := by unfold u; omega
        have h₂ : m-n = 2*v := by unfold v; omega
        have h₃ : u+v = m := by omega
        have h₄ : u-v = n := by omega
        apply ih u (by omega) v (by omega) (by omega)
        refine rescale (d := 2) (by decide) ?_ hs
        unfold area
        rw [h₁, h₂, h₃, h₄]
        ring
      · obtain ⟨x,y,hx,hy,hyx,hxy⟩ :=
          descend_squares hn hlt hop hs (square_factors hp h3 hlt hc hop hs)
        exact ih x hx y hy hyx hxy
    · obtain ⟨d, hd, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hyx : y < x := Nat.lt_of_mul_lt_mul_left hlt
      have hy : 0 < y := Nat.pos_of_mul_pos_left hn
      have hx : x < d*x := by
        have := Nat.mul_le_mul_right x hd.two_le
        omega
      apply ih x hx y hy hyx
      refine rescale (d := d*d) (Nat.mul_pos hd.pos hd.pos) ?_ hs
      unfold area
      rw [← Nat.mul_add, ← Nat.mul_sub]
      ring

end PrimeTwists.Congruent.Descent
