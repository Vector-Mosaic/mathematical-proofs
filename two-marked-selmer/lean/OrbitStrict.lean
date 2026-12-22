import OrbitRationalRoot

/-! On the good cylinder with split prime p, localization at p
excludes all marked branches. Hence only the zero class is reducible. -/
noncomputable section
namespace TwoMarked.Orbit

variable {p : ℕ} [Fact p.Prime] {x : Label} {B : Mat ℚ}

theorem split_regular (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    (weier (x.1 : ℚ) x.2.1 x.2.2.1 x.2.2.2).Δ ≠ 0 ∧ (x.2.2.1 : ℚ) + 2*x.2.2.2 ≠ 0 := by
  constructor
  · have hd : (model x).Δ ≠ 0 := fun he =>
      Witness.good_reduction hp (Or.inl hx) (by rw [he]; exact dvd_zero _)
    have hm : (model x).map (Int.castRingHom ℚ) =
        weier (x.1 : ℚ) x.2.1 x.2.2.1 x.2.2.2 := by
      ext <;> simp [model,third,WeierstrassCurve.map,weier]
    rw [← hm, WeierstrassCurve.map_Δ]
    exact Int.cast_ne_zero.mpr hd
  · intro h
    apply Witness.noRepeated hp hx
    apply Or.inr
    apply Or.inr
    unfold third
    have he : x.2.2.1 + 2*x.2.2.2 = 0 := by exact_mod_cast h
    omega

theorem strict_irreducible (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (hl : label B = ((x.1:ℚ),(x.2.1:ℚ),(x.2.2.1:ℚ),(x.2.2.2:ℚ)))
    (hpB : ∃ g : G ℚ_[p], g • B0 (x.1:ℚ_[p]) x.2.1 x.2.2.1 x.2.2.2 =
      (algebraMap ℚ ℚ_[p]).mapMatrix B)
    (hn : ¬ ∃ g : G ℚ, g • B0 (x.1 : ℚ) x.2.1 x.2.2.1 x.2.2.2 = B) :
    Irreducible B := by
  intro i
  by_cases hi : i = 0
  · subst i
    obtain ⟨hd,hr⟩ := split_regular hp hx
    exact fun h => hn ((zero_iff_root hl hd hr).mpr h)
  exact exclude_pencils hp hx hpB hi

end TwoMarked.Orbit
