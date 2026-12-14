module

public import PrimeTwists.Seed

@[expose] public section

/-!
# A fixed complementary twist for a positive family

The choice of the signed fundamental discriminant is uniform in the local
prescription. When the positive indices are 3 modulo 4, the base curve becomes
the twist by -1 and the signed parameter is negative. The varying curve in
the final derivative is always the original curve twisted by the positive index.
-/

namespace PrimeTwists

open scoped ENat

theorem localClass.trans {S : Finset ℕ} {a b c : ℤ}
    (h : localClass S a b) (k : localClass S b c) : localClass S a c :=
  ⟨k.1.trans h.1, fun p hp hprime => (k.2 p hp hprime).trans (h.2 p hp hprime)⟩

theorem localClass.symm {S : Finset ℕ} {a b : ℤ}
    (h : localClass S a b) : localClass S b a :=
  ⟨h.1.symm, fun p hp hprime => (h.2 p hp hprime).symm⟩

theorem localClass.scale {S : Finset ℕ} {a b : ℤ}
    (h : localClass S a b) (c : ℤ) : localClass S (c * a) (c * b) := by
  refine ⟨h.1.mul_left c, ?_⟩
  intro p hp hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  rw [legendreSym.mul, legendreSym.mul, h.2 p hp hprime]

/-- The arithmetic and analytic data fixed before choosing the reduction prime.
The global analytic assumptions are recorded explicitly. -/
structure PairedFamily (N : ShortCurve → ℕ) (w : ShortCurve → ℤˣ)
    (L : ShortCurve → ℂ → ℂ) (E : ShortCurve) (M : ℕ) (a : ℤ) where
  B : ShortCurve
  ε : ℤˣ
  m₀ : ℕ
  D : ℤ
  hM : M ≠ 0
  h8 : 8 ∣ M
  ha : IsCoprime a (M : ℤ)
  hN : (N B).primeFactors ⊆ M.primeFactors
  hB : (ε = 1 ∧ B = E) ∨ (ε = -1 ∧ B = E.negTwist)
  adjusted : (ε : ℤ) * a ≡ 1 [ZMOD 4]
  large : 1 < m₀
  squarefree : Squarefree m₀
  coprime : m₀.Coprime M
  localSeed : localClass M.primeFactors a m₀
  D_ne : (D : ℚ) ≠ 0
  D_large : 4 < D.natAbs
  D_squarefree : Squarefree D
  D_mod : D ≡ 1 [ZMOD 4]
  D_coprime : D.natAbs.Coprime M
  D_seed : D.natAbs.Coprime m₀
  D_sign : D.sign = -(ε : ℤ)
  D_local : localClass M.primeFactors ((ε : ℤ) * a) D
  seed_order : Seed.MinimalTwist w L E m₀
  D_order : Seed.MinimalTwist w L B D
  hL : ∀ F, Continues F (L F)
  hFE : ∀ F, FunctionalEquation (L F) (N F) (w F)
  rule : ∀ F, Seed.OddRootTwistRule F (N F) w

namespace PairedFamily

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ} {L : ShortCurve → ℂ → ℂ}
variable {E : ShortCurve} {M : ℕ} {a : ℤ}

private theorem unit_square (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private theorem normalized_twist {B : ShortCurve} {ε : ℤˣ}
    (hb : (ε = 1 ∧ B = E) ∨ (ε = -1 ∧ B = E.negTwist)) {m : ℕ}
    (hm : (m : ℚ) ≠ 0) {d : ℤ} (hd : (d : ℚ) ≠ 0) (he : (ε : ℤ) * m = d) :
    B.twist d hd = E.twist m hm := by
  subst d
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · simp [ShortCurve.negTwist, ShortCurve.twist_twist]

/-- One application of the paired seed theorem in the adjusted prescription. -/
theorem «exists» (hL : ∀ F, Continues F (L F))
    (hFE : ∀ F, FunctionalEquation (L F) (N F) (w F))
    (rule : ∀ F, Seed.OddRootTwistRule F (N F) w)
    (split : Seed.BFHSplitInput N w L) (E : ShortCurve) {M : ℕ} {a : ℤ}
    (hM : M ≠ 0) (h8 : 8 ∣ M) (hE : (N E).primeFactors ⊆ M.primeFactors)
    (hneg : (N E.negTwist).primeFactors ⊆ M.primeFactors) (ha : IsCoprime a (M : ℤ)) :
    Nonempty (PairedFamily N w L E M a) := by
  have hodd : ¬(2 : ℤ) ∣ a := by
    have hc : a.natAbs.Coprime M := Int.isCoprime_iff_nat_coprime.mp ha
    have hc2 := hc.of_dvd_right (dvd_trans (by decide : 2 ∣ 8) h8)
    intro h
    exact Nat.prime_two.coprime_iff_not_dvd.mp hc2.symm (Int.natCast_dvd.mp h)
  obtain ⟨ε, B, hB, h4, hN⟩ : ∃ (ε : ℤˣ) (B : ShortCurve),
      ((ε = 1 ∧ B = E) ∨ (ε = -1 ∧ B = E.negTwist)) ∧
      (ε : ℤ) * a ≡ 1 [ZMOD 4] ∧ (N B).primeFactors ⊆ M.primeFactors := by
    by_cases h : a ≡ 1 [ZMOD 4]
    · exact ⟨1, E, .inl ⟨rfl, rfl⟩, by simpa, hE⟩
    · refine ⟨-1, E.negTwist, .inr ⟨rfl, rfl⟩, ?_, hneg⟩
      simp only [Units.val_neg, Units.val_one, neg_one_mul]
      unfold Int.ModEq at *
      omega
  have hu := (isCoprime_mul_unit_left_left ε.isUnit a (M : ℤ)).mpr ha
  obtain ⟨d, D, hd, hD, hl, hbig, hsq, hsqD, _, hD4, hs, hsD, hc, hcD, hcop, _, _,
    hloc, hlocD, _, _, _, _, hmin, hminD, _⟩ :=
    Seed.paired_seed hL hFE rule split B hM h8 hN hu h4 ε ∅ 1
  have he : (ε : ℤ) * d.natAbs = d := by rw [← hs, Int.sign_mul_natAbs]
  have hms : localClass M.primeFactors a d.natAbs := by
    have h := hloc.scale (ε : ℤ)
    rw [← mul_assoc, unit_square, one_mul] at h
    rwa [← he, ← mul_assoc, unit_square, one_mul] at h
  have hm : (d.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hseed : Seed.MinimalTwist w L E d.natAbs := by
    obtain ⟨_, horder⟩ := hmin
    rw [normalized_twist hB hm hd he] at horder
    refine ⟨by simpa only [Int.cast_natCast] using hm, ?_⟩
    simpa only [Int.cast_natCast] using horder
  exact ⟨⟨B, ε, d.natAbs, D, hM, h8, ha, hN, hB, h4, hl, Int.squarefree_natAbs.mpr hsq,
    hc, hms, hD, hbig, hsqD, hD4, hcD, hcop, hsD, hloc.trans hlocD,
    hseed, hminD, hL, hFE, rule⟩⟩

variable (P : PairedFamily N w L E M a) {m : ℕ}

/-- The signed discriminant parameter. -/
def d (m : ℕ) : ℤ := (P.ε : ℤ) * m

theorem m₀_ne : (P.m₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr P.squarefree.ne_zero

theorem odd : Odd P.m₀ :=
  (P.coprime.of_dvd_right (dvd_trans (by decide : 2 ∣ 8) P.h8)).odd_of_right

theorem d_abs (m : ℕ) : (P.d m).natAbs = m := by
  rcases Int.units_eq_one_or P.ε with h | h <;> simp [d, h]

theorem d_ne (hm : (m : ℚ) ≠ 0) : (P.d m : ℚ) ≠ 0 := by
  rw [Int.cast_ne_zero, ← Int.natAbs_ne_zero, P.d_abs]
  exact Nat.cast_ne_zero.mp hm

theorem d_sign (hm : (m : ℚ) ≠ 0) : (P.d m).sign = (P.ε : ℤ) := by
  rw [d, Int.sign_mul, Int.sign_natCast_of_ne_zero (Nat.cast_ne_zero.mp hm), mul_one]
  rcases Int.units_eq_one_or P.ε with h | h <;> simp [h]

theorem d_squarefree (hsq : Squarefree m) : Squarefree (P.d m) := by
  rwa [← Int.squarefree_natAbs, P.d_abs]

theorem d_mod (hr : localClass M.primeFactors a m) : P.d m ≡ 1 [ZMOD 4] :=
  ((hr.1.mul_left (P.ε : ℤ)).of_dvd (by decide : (4 : ℤ) ∣ 8)).trans P.adjusted

theorem d_local (hr : localClass M.primeFactors a m) :
    localClass M.primeFactors (P.d m) P.D :=
  (hr.scale (P.ε : ℤ)).symm.trans P.D_local

/-- Equality of the actual short models, including the negative parameter branch. -/
theorem twist_eq (hm : (m : ℚ) ≠ 0) :
    P.B.twist (P.d m) (P.d_ne hm) = E.twist m hm :=
  normalized_twist P.hB hm (P.d_ne hm) rfl

/-- The discriminant product attached to an index. For squarefree indices
coprime to `D`, this will be a negative fundamental discriminant. -/
def Δ (m : ℕ) : ℤ := P.D * P.d m

theorem Δ_eq (m : ℕ) : P.Δ m = -(P.D.natAbs : ℤ) * m := by
  calc
    P.Δ m = (P.D.sign * (P.D.natAbs : ℤ)) * P.d m := by rw [Int.sign_mul_natAbs]; rfl
    _ = -((P.ε : ℤ) * (P.ε : ℤ)) * (P.D.natAbs : ℤ) * m := by
      rw [P.D_sign, d]
      ring
    _ = _ := by rw [unit_square]; ring

theorem Δ_lt (hm : 0 < m) : P.Δ m < -4 := by
  have h : 4 < P.D.natAbs * m := P.D_large.trans_le (Nat.le_mul_of_pos_right _ hm)
  rw [P.Δ_eq, neg_mul, neg_lt_neg_iff]
  exact_mod_cast h

theorem Δ_squarefree (hsq : Squarefree m) (hcD : P.D.natAbs.Coprime m) :
    Squarefree (P.Δ m) := by
  rw [← Int.squarefree_natAbs, Δ, Int.natAbs_mul, P.d_abs]
  exact (Nat.squarefree_mul hcD).mpr ⟨Int.squarefree_natAbs.mpr P.D_squarefree, hsq⟩

theorem Δ_mod (hr : localClass M.primeFactors a m) : P.Δ m ≡ 1 [ZMOD 4] := by
  simpa only [Δ, mul_one] using P.D_mod.mul (P.d_mod hr)

theorem fundamental (hsq : Squarefree m) (hr : localClass M.primeFactors a m)
    (hcD : P.D.natAbs.Coprime m) :
    P.Δ m < -4 ∧ Squarefree (P.Δ m) ∧ P.Δ m ≡ 1 [ZMOD 4] :=
  ⟨P.Δ_lt (Nat.pos_of_ne_zero hsq.ne_zero), P.Δ_squarefree hsq hcD, P.Δ_mod hr⟩

theorem seed_fundamental :
    P.Δ P.m₀ < -4 ∧ Squarefree (P.Δ P.m₀) ∧ P.Δ P.m₀ ≡ 1 [ZMOD 4] :=
  P.fundamental P.squarefree P.localSeed P.D_seed

/-- The local square conditions hold at all eligible indices, including indices
with square factors. -/
theorem split (hc : m.Coprime M) (hr : localClass M.primeFactors a m) :
    localClass M.primeFactors 1 (P.Δ m) :=
  Seed.product_split (by rwa [P.d_abs]) (P.d_mod hr) (P.d_local hr)

theorem split_at_conductor (hc : m.Coprime M) (hr : localClass M.primeFactors a m) :
    localClass (N P.B).primeFactors 1 (P.Δ m) :=
  ⟨(P.split hc hr).1, fun p hp => (P.split hc hr).2 p (P.hN hp)⟩

theorem seed_split : localClass M.primeFactors 1 (P.Δ P.m₀) :=
  P.split P.coprime P.localSeed

/-- Only prime support of the conductor is needed. -/
theorem conductor_coprime (hc : m.Coprime M) : m.Coprime (N P.B) := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro q hq hdiv
  have hqM := P.hN (Nat.mem_primeFactors.mpr ⟨hq, hdiv, (P.hFE P.B).1.ne'⟩)
  exact hq.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hqM))

/-- The complementary factor has the opposite root number throughout the
positive squarefree family. -/
theorem opposite (hm : (m : ℚ) ≠ 0) (hsq : Squarefree m)
    (hc : m.Coprime M) (hr : localClass M.primeFactors a m) :
    (w (P.B.twist P.D P.D_ne) : ℤ) = -(w (E.twist m hm) : ℤ) := by
  have he := Seed.compare_signs (P.rule P.B) P.hN (P.d_ne hm) P.D_ne
    (P.d_squarefree hsq) P.D_squarefree (P.d_mod hr)
    (by rw [P.d_abs]; exact P.conductor_coprime hc) (P.conductor_coprime P.D_coprime)
    (P.d_local hr)
  rwa [P.D_sign, P.d_sign hm, neg_mul, unit_square, neg_one_mul, P.twist_eq hm] at he

theorem constant_sign (hm : (m : ℚ) ≠ 0) (hsq : Squarefree m)
    (hc : m.Coprime M) (hr : localClass M.primeFactors a m) :
    w (E.twist m hm) = w (E.twist P.m₀ P.m₀_ne) := by
  apply Units.ext
  apply neg_injective
  rw [← P.opposite hm hsq hc hr, ← P.opposite P.m₀_ne P.squarefree P.coprime P.localSeed]

/-- The fixed factor works simultaneously for every squarefree positive index
in the prescription. Coprimality to `D` is needed for the fundamental
discriminant argument above, but plays no role in differentiating the product. -/
theorem factor (hm : (m : ℚ) ≠ 0) (hsq : Squarefree m)
    (hc : m.Coprime M) (hr : localClass M.primeFactors a m) :
    deriv (fun s => L (P.B.twist P.D P.D_ne) s * L (E.twist (m : ℚ) hm) s) 1 ≠ 0 ↔
      analyticOrderAt (L (E.twist (m : ℚ) hm)) 1 =
        (minimumRank (w (E.twist (m : ℚ) hm) : ℤ) : ℕ∞) := by
  obtain ⟨_, _, hD⟩ := P.D_order
  rw [P.opposite hm hsq hc hr] at hD
  exact (P.hL (E.twist m hm)).paired_derivative (P.hL (P.B.twist P.D P.D_ne))
    (P.hFE (E.twist m hm)) hD

theorem seed_derivative :
    deriv (fun s => L (P.B.twist P.D P.D_ne) s * L (E.twist P.m₀ P.m₀_ne) s) 1 ≠ 0 := by
  apply (P.factor P.m₀_ne P.squarefree P.coprime P.localSeed).mpr
  obtain ⟨_, _, h⟩ := P.seed_order
  simpa only [Int.cast_natCast] using h

#print axioms PairedFamily.exists
#print axioms twist_eq
#print axioms Δ_eq
#print axioms fundamental
#print axioms seed_fundamental
#print axioms split
#print axioms split_at_conductor
#print axioms seed_split
#print axioms opposite
#print axioms constant_sign
#print axioms factor
#print axioms seed_derivative

end PairedFamily
end PrimeTwists
