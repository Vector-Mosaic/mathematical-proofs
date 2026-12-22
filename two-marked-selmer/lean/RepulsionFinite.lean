import RepulsionScale
import Component
import ComponentDup

/-! # The finite part of the repulsion partition

On each normalized model colour the points by their local components at
primes dividing its discriminant. Equal colours force smooth reduction of
the difference at every finite prime, and so the unreduced homogeneous
doubling orbit of that difference stays primitive. -/

noncomputable section
namespace TwoMarked.Repulsion
open Component Finset
open scoped Classical

variable {A B : ℤ} {z w : Pair}

theorem primitive_of_smooth {P : Points A B}
    (hm : ∀ (p : ℕ) [Fact p.Prime], localize p A B P ∈ smooth p A B) :
    PrimitiveOrbit P := by
  intro u v hu hc n
  induction n with
  | zero => exact hc
  | succ n ih =>
    apply primitive_double (hu.orbit_rep n) ih
    intro p hp
    rw [map_nsmul]
    exact (smooth p A B).nsmul_mem (hm p) _

private lemma colors_pos (p : ℕ) : 0 < colors p A B := by
  unfold colors
  split_ifs <;> omega

private lemma color_one (p : ℕ) [hp : Fact p.Prime] (hd : (short A B).Δ ≠ 0) :
    ∃ c : Pair → Fin (colors p A B), ∀ z w, OnCurve A B z → OnCurve A B w →
      Reduced A B z → Reduced A B w → c z = c w →
      localize p A B (point A B z - point A B w) ∈ smooth p A B := by
  by_cases h : (p:ℤ)^4 ∣ A ∧ (p:ℤ)^6 ∣ B
  · refine ⟨fun _ => ⟨0,colors_pos p⟩,?_⟩
    intro z w hz hw hzr hwr _
    rw [map_sub,hz.point_eq hd,hw.point_eq hd]
    exact (smooth p A B).sub_mem
      (smooth_of_unit p h (hzr.not_dvd hz hp.out h.1 h.2) (hz.nonsingular hd))
      (smooth_of_unit p h (hwr.not_dvd hw hp.out h.1 h.2) (hw.nonsingular hd))
  · obtain ⟨c,hc⟩ := coloring p A B hd h
    refine ⟨fun z => c (localize p A B (point A B z)),?_⟩
    intro z w _ _ _ _ he
    rw [map_sub]
    exact hc _ _ he

abbrev Bad (A B : ℤ) := (short A B).Δ.natAbs.primeFactors
abbrev FiniteColor (A B : ℤ) := (p : ↥(Bad A B)) → Fin (colors p.val A B)

private lemma prime_bad (p : ↥(Bad A B)) : Fact p.val.Prime :=
  ⟨(Nat.mem_primeFactors.mp p.property).1⟩

theorem finite_coloring (hd : (short A B).Δ ≠ 0) :
    ∃ c : Pair → FiniteColor A B, ∀ z w, OnCurve A B z → OnCurve A B w →
      Reduced A B z → Reduced A B w → c z = c w →
      PrimitiveOrbit (point A B z - point A B w) := by
  classical
  let c : Pair → FiniteColor A B := fun z p =>
    (@color_one A B p.val (prime_bad p) hd).choose z
  refine ⟨c,?_⟩
  intro z w hz hw hzr hwr h
  apply primitive_of_smooth
  intro p hp
  by_cases hdiv : p ∣ (short A B).Δ.natAbs
  · have hmem : p ∈ Bad A B := Nat.mem_primeFactors.mpr ⟨hp.out,hdiv,(Int.natAbs_pos.mpr hd).ne'⟩
    exact (color_one p hd).choose_spec z w hz hw hzr hwr (congrFun h ⟨p,hmem⟩)
  · rw [smooth_eq_top A B hdiv]
    exact AddSubgroup.mem_top _

private lemma local_count (p : ℕ) (hp : p ∈ Bad A B) :
    colors p A B ≤ ((short A B).Δ.natAbs.factorization p + 1)^6 := by
  obtain ⟨hprime,hdiv,hne⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hprime.factorization_pos_of_dvd hne hdiv
  unfold colors
  rw [ite_eq_left hdiv,Nat.padicValNat_def,← Nat.factorization_def _ hprime]
  let e := (short A B).Δ.natAbs.factorization p
  have h₁ : 10 ≤ (e+1)^4 :=
    le_trans (show 10 ≤ (1+1 : ℕ)^4 by decide) (Nat.pow_le_pow_left (Nat.add_le_add_right hpos _) _)
  have h₂ : max 4 e ≤ (e+1)^2 := by
    have : 1 ≤ e := hpos
    exact max_le (by nlinarith) (by nlinarith)
  rw [show 6 = 4+2 by rfl,pow_add]
  exact Nat.mul_le_mul (le_trans (by split <;> decide : (if p ≤ 3 then 10 else 1) ≤ 10) h₁) h₂

/-- Each prime costs a fixed power of its contribution to the divisor function. -/
theorem finite_color_card (hd : (short A B).Δ ≠ 0) :
    Fintype.card (FiniteColor A B) ≤ (short A B).Δ.natAbs.divisors.card^6 := by
  rw [Fintype.card_pi,Nat.card_divisors (Int.natAbs_pos.mpr hd).ne',← Finset.prod_pow]
  simp only [Fintype.card_fin]
  rw [prod_coe_sort (Bad A B) (fun p => colors p A B)]
  exact Finset.prod_le_prod local_count

end TwoMarked.Repulsion
