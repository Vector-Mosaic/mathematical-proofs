import ThirtyTwo

/-! Elementary descent for the congruent number curve at primes 3 modulo 8.
The parity-normalized Euclidean factors are pairwise coprime. Three of them
must be squares by their residues modulo eight. -/

namespace PrimeTwists.Congruent.Descent

/-- Area of the right triangle with legs `m² - n²` and `2mn`, for `m > n`. -/
def area (m n : ℕ) : ℕ := m * n * (m+n) * (m-n)

private theorem square_left {a b : ℕ} (hc : a.Coprime b)
    (hs : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨c, hc'⟩ := hs
  have hu : IsUnit (gcd a b) := Nat.isUnit_iff.mpr hc.gcd_eq_one
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hu
    (show a*b = c^2 by rw [sq, hc'])
  exact ⟨d, hd.trans (sq d)⟩

private def Eligible (p a : ℕ) : Prop := IsSquare a ∨ (p ∣ a ∧ IsSquare (p*a))

private theorem eligible {a b p : ℕ} (hp : p.Prime) (hc : a.Coprime b)
    (hs : IsSquare (p*(a*b))) : Eligible p a := by
  by_cases hd : p ∣ a
  · right
    rw [← mul_assoc] at hs
    exact ⟨hd, square_left ((hc.of_dvd_left hd).mul_left hc) hs⟩
  · left
    rw [mul_left_comm] at hs
    exact square_left ((hp.coprime_iff_not_dvd.mpr hd).symm.mul_right hc) hs

private theorem square_residue {a : ℕ} (h : IsSquare a) :
    a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 4 := by
  obtain ⟨u, rfl⟩ := h
  have finite : ∀ r : Fin 8, r.val * r.val % 8 = 0 ∨ r.val * r.val % 8 = 1 ∨
      r.val * r.val % 8 = 4 := by decide
  rw [Nat.mul_mod]
  exact finite ⟨u%8, Nat.mod_lt _ (by decide)⟩

private theorem exceptional_residue {p a : ℕ} (h3 : p % 8 = 3) (h : IsSquare (p*a)) :
    a % 8 = 0 ∨ a % 8 = 3 ∨ a % 8 = 4 := by
  have h' := square_residue h
  rw [Nat.mul_mod, h3] at h'
  omega

private theorem Eligible.residue {p a : ℕ} (h : Eligible p a) (h3 : p % 8 = 3) :
    a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 4 := by
  rcases h with h | ⟨_, h⟩
  · have := square_residue h
    omega
  · have := exceptional_residue h3 h
    omega

private theorem Eligible.square {p a : ℕ} (h : Eligible p a) (h3 : p % 8 = 3)
    (h1 : a % 8 = 1) : IsSquare a := by
  rcases h with h | ⟨_, h⟩
  · exact h
  · have := exceptional_residue h3 h
    omega

private theorem Eligible.dvd {p a : ℕ} (h : Eligible p a) (h3 : a % 8 = 3) : p ∣ a := by
  rcases h with h | ⟨h, _⟩
  · have := square_residue h
    omega
  · exact h

theorem square_factors {p m n : ℕ} (hp : p.Prime) (h3 : p % 8 = 3)
    (hlt : n < m) (hc : m.Coprime n) (hop : m % 2 ≠ n % 2)
    (hs : IsSquare (p * area m n)) :
    IsSquare (m-n) ∧ IsSquare m ∧ IsSquare (m+n) := by
  have hma : m.Coprime (m+n) := Nat.coprime_self_add_right.mpr hc
  have hmd : m.Coprime (m-n) := (Nat.coprime_self_sub_right hlt.le).mpr hc
  have hna : n.Coprime (m+n) := Nat.coprime_add_self_right.mpr hc.symm
  have hnd : n.Coprime (m-n) := (Nat.coprime_sub_self_right hlt.le).mpr hc.symm
  have had : (m+n).Coprime (m-n) := by
    have h2 : (m+n).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have h := h2.mul_right hma.symm
    rw [show 2*m = (m+n)+(m-n) by omega, Nat.coprime_self_add_right] at h
    exact h
  have hm := eligible hp ((hc.mul_right hma).mul_right hmd)
    (by rw [show m * (n * (m+n) * (m-n)) = area m n by unfold area; ring]; exact hs)
  have ha := eligible hp ((hma.symm.mul_right hna.symm).mul_right had)
    (by rw [show (m+n) * (m*n*(m-n)) = area m n by unfold area; ring]; exact hs)
  have hd := eligible hp ((hmd.symm.mul_right hnd.symm).mul_right had.symm)
    (by rw [show (m-n) * (m*n*(m+n)) = area m n by unfold area; ring]; exact hs)
  have hm' := hm.residue h3
  have ha' : (m+n) % 8 = 1 ∨ (m+n) % 8 = 3 := by have := ha.residue h3; omega
  have hd' : (m-n) % 8 = 1 ∨ (m-n) % 8 = 3 := by have := hd.residue h3; omega
  have hne : ¬ ((m+n) % 8 = 3 ∧ (m-n) % 8 = 3) := by
    rintro ⟨ha3, hd3⟩
    exact hp.coprime_iff_not_dvd.mp (had.of_dvd_left (ha.dvd ha3)) (hd.dvd hd3)
  exact ⟨hd.square h3 (by omega), hm.square h3 (by omega), ha.square h3 (by omega)⟩

end PrimeTwists.Congruent.Descent
