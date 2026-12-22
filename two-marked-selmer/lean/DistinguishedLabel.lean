import DistinguishedCount
import ArithmeticCells
import WitnessQuartic

open TwoMarked.Exhaust TwoMarked.Moving
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 800000

variable {m N p : ℕ} {x : Label} {R ρ h₀ : ℝ}

lemma abs_height {a : ℤ} {n k : ℕ} (hn : n ≠ 0) (hr : 1 ≤ R)
    (hk : k*n=24) (ha : a.natAbs^n ≤ N) (hN : R^24 = (N:ℝ)) : |(a:ℝ)| ≤ R^k := by
  apply le_of_pow_le_pow_left₀ hn (by positivity)
  rw [← pow_mul,hk,hN]
  simpa using (Nat.cast_le.mpr ha : ((a.natAbs^n:ℕ):ℝ) ≤ N)

lemma of_height (h : height x ≤ N) (hr : 1 ≤ R) (hN : R^24 = (N:ℝ)) :
    Height x.1 x.2.1 x.2.2.1 x.2.2.2 (third x) R := by
  simp only [height,max_le_iff] at h
  exact ⟨hr,abs_height (by decide) hr (by decide) h.1 hN,
    abs_height (by decide) hr (by decide) h.2.1 hN,
    abs_height (by decide) hr (by decide) h.2.2.1 hN,
    abs_height (by decide) hr (by decide) h.2.2.2.1 hN,
    abs_height (by decide) hr (by decide) h.2.2.2.2 hN⟩

theorem avoid_of_quartic {a b r s h c : ℤ}
    (hs : s+h = -r) (hc : c = s*h-r^2)
    (hq : ∀ t : ℚ, Witness.quartic (a:ℚ) b c r t ≠ 0) :
    Avoid a b r s h := by
  intro X Y hn hE
  by_cases hy : Y=0
  · subst Y
    simp [form] at hE
    simp [hE] at hn
  have hY : (Y:ℚ) ≠ 0 := by exact_mod_cast hy
  apply hq ((X:ℚ)/Y)
  have hE' : form (a:ℚ) b r s h X Y = 0 := by
    unfold form at *
    exact_mod_cast hE
  rw [hc]
  unfold form at hE'
  rw [← Int.cast_add,hs] at hE'
  unfold Witness.quartic
  push_cast at *
  field_simp
  linear_combination hE'

lemma distinct_mod {a b : ℤ} (ha : |(a:ℝ)| ≤ R^4) (hb : |(b:ℝ)| ≤ R^4)
    (hp : 2*R^4 < (p:ℝ)) (hne : a ≠ b) : (a:ZMod p) ≠ b := by
  intro eq
  have hd : (p:ℤ) ∣ a-b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [eq])
  have hh : (p:ℝ) ≤ |(a:ℝ)-b| := by
    have hc := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
    simpa using (Nat.cast_le.mpr hc : (((p:ℤ).natAbs):ℝ) ≤ ((a-b).natAbs:ℝ))
  linarith [abs_sub (a:ℝ) (b:ℝ)]

theorem prepare_label {u : Coverage.Quad m} (hu : Witnessed u)
    (hx : x ∈ unitFamily u N)
    (hN : R^24 = (N:ℝ)) (Z : Zone ρ R h₀) (hp : ρ^2 = (p:ℝ))
    (hp3 : 3 < p) (hsize : 2*R^4 < (p:ℝ))
    (hs : square N x p) (hc : ¬ p ∣ (model x).c₄.natAbs) :
    ∃ i q, many q R h₀ (rotate i x) := by
  obtain ⟨q,_,hq,_,h101,_,_,_,_,ht⟩ := tests hu
  have hg := (ht _ _ hx).1
  have hn := Witness.noRepeated h101 hg
  simp only [UpperBound.Repeated,not_or] at hn
  have hh := of_height (mem_below.mp hx).2.1 Z.r_one hN
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff (2:ℕ) p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff (3:ℕ) p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
  let _ : Fact p.Prime := ⟨hs.1⟩
  have he : Nodal.marked x.1 x.2.1 x.2.2.1 x.2.2.2 (third x) = model x := by
    simp [Nodal.marked,model,third]
  obtain ⟨τ⟩ := chart_exists _ _ _ _ _ h2 h3
    (distinct_mod hh.r_bound hh.s_bound hsize hn.1)
    (distinct_mod hh.r_bound hh.h_bound hsize hn.2.1)
    (distinct_mod hh.s_bound hh.h_bound hsize hn.2.2)
    (by rw [he]; simpa [← Int.natAbs_dvd_natAbs] using hc)
    (by rw [he]; simpa [← Int.natAbs_dvd_natAbs] using hs.2.2)
  apply τ.prepare Z hp hh rfl
  · exact avoid_of_quartic (by unfold third; ring) (by simp [model,third]; ring)
      (Witness.noQuartic h101 hg (Or.inl rfl))
  · exact avoid_of_quartic (by unfold third; ring) (by simp [model,third]; ring)
      (Witness.noQuartic h101 hg (Or.inr (Or.inr rfl)))
  · exact avoid_of_quartic (by unfold third; ring) (by simp [model,third]; ring)
      (Witness.noQuartic h101 hg (Or.inr (Or.inl rfl)))

end TwoMarked.Distinguished
