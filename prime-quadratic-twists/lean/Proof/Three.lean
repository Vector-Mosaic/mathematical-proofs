import ThreeRational

/-! A positive proportion of primes whose two signed twists both have rank zero. -/

namespace PrimeTwists.Congruent

/-- The Frobenius class in a cyclotomic field selected by a prime representative. -/
theorem residue_class {a m : ℕ} (ha : a.Prime) (hm : 0 < m) (hc : a.Coprime m) :
    ChebotarevClass (fun p => p % m = a % m) := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨χ, hopen, hfr⟩ := cyclotomic_units_of_frobenius m hm frob frob_spec
  apply OnClass.arithmetic
  refine ⟨m, hm.ne', χ.ker, inferInstance, ?_, ?_, frob a, ?_⟩
  · exact hopen {1}
  · exact inferInstance
  · rintro p hp hpm ⟨g, hg⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul,
      map_inv, mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one] at hg
    rw [hfr a ha hc, hfr p hp hpm] at hg
    have h : (p : ZMod m) = (a : ZMod m) := congrArg Units.val hg.symm
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h

theorem three_class : ChebotarevClass (fun p => p % 8 = 3) :=
  residue_class (a := 3) (m := 8) (by decide) (by decide) (by decide)

theorem both_zero_class : ChebotarevClass (fun p => RankAt E 0 p ∧ NegRankAt E 0 p) := by
  refine three_class.mono fun p hp h => ⟨⟨hp, ?_⟩, ⟨hp, ?_⟩⟩
  · simpa using rank_zero_three hp h
  · simpa using neg_rank_zero_three hp h

theorem zero_class : ChebotarevClass (RankAt E 0) :=
  both_zero_class.mono fun _ _ h => h.1

theorem neg_zero_class : ChebotarevClass (NegRankAt E 0) :=
  both_zero_class.mono fun _ _ h => h.2

theorem zero_proportion : PrimeProportion (RankAt E 0) := zero_class.proportion

theorem neg_zero_proportion : PrimeProportion (NegRankAt E 0) := neg_zero_class.proportion

theorem both_zero_proportion : PrimeProportion (fun p => RankAt E 0 p ∧ NegRankAt E 0 p) :=
  both_zero_class.proportion

#print axioms both_zero_class
#print axioms both_zero_proportion

end PrimeTwists.Congruent
