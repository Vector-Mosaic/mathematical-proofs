import BidegreeHyperCells

/-!
# Integral scales for hyperplane counting

Use cubic shells (k−1)³ < e ≤ k³. When the scale M satisfies
6 R³ ≤ p⁴ M⁶, the cells per normal are O((M/k)^10). The shell
itself has O(k^11) normals and so contributes O(p k M^10).
-/

namespace TwoMarked.Bidegree

variable {p R k M T e : ℕ}

lemma power_reflect {a b d : ℕ} (hd : 0 < d) (h : a^d ≤ b^d) : a ≤ b := by
  by_contra! hh
  exact h.not_gt (pow_lt_pow_left₀ hh (Nat.zero_le _) hd.ne')

def shellTop (p : ℕ) := Nat.nthRoot 12 p + 1

lemma shellTop_small (hp : p.Prime) : (shellTop p)^12 ≤ 4096*p := by
  have h : Nat.nthRoot 12 p ^ 12 ≤ p := Nat.pow_nthRoot_le (Or.inl (by decide))
  by_cases h₀ : Nat.nthRoot 12 p = 0
  · unfold shellTop
    rw [h₀]
    norm_num
    have := hp.pos
    omega
  calc
    _ ≤ (2 * Nat.nthRoot 12 p)^12 := Nat.pow_le_pow_left (by unfold shellTop; omega) _
    _ = 4096 * Nat.nthRoot 12 p ^ 12 := by rw [mul_pow]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ h

lemma shellTop_large (hp : p.Prime) : 6*(dualRadius p)^3 ≤ p^4*(shellTop p)^6 := by
  have h₁ : p.sqrt ≤ (shellTop p)^6 := by
    apply power_reflect (by decide : 0 < 2)
    rw [←pow_mul]
    exact (show p.sqrt^2 ≤ p by rw [sq]; exact Nat.sqrt_le p).trans
      (Nat.lt_pow_nthRoot_add_one (by decide : (12:ℕ) ≠ 0) p).le
  have h₂ : 6*dualRadius p ≤ p * p.sqrt := by
    have hs : 1000*dualRadius p ≤ p*(p.sqrt+1) := Nat.mul_div_le _ _
    have ht := Nat.sqrt_pos.mpr hp.pos
    nlinarith
  calc
    _ ≤ (6*dualRadius p)^3 := by nlinarith [Nat.zero_le ((dualRadius p)^3)]
    _ ≤ (p*p.sqrt)^3 := Nat.pow_le_pow_left h₂ _
    _ = p^3 * (p.sqrt*p.sqrt)*p.sqrt := by ring
    _ ≤ p^3*p*(shellTop p)^6 := by gcongr; exact Nat.sqrt_le p
    _ = _ := by ring

def hyperStep (p e : ℕ) := Nat.nthRoot 3 (p^4*e^2) / 54

lemma hyperStep_small (hp : p.Prime) (he : 0 < e) :
    6*(27*hyperStep p e)^3 < p^4*e^2 := by
  have h : (54*hyperStep p e)^3 ≤ p^4*e^2 :=
    (Nat.pow_le_pow_left (Nat.mul_div_le _ _) 3).trans (Nat.pow_nthRoot_le (Or.inl (by decide)))
  have h₀ : 0 < p^4*e^2 := Nat.mul_pos (pow_pos hp.pos _) (pow_pos he _)
  nlinarith

lemma hyperStep_large (p e : ℕ) : p^4*e^2 ≤ (54*(hyperStep p e+1))^3 := by
  have h := Nat.lt_pow_nthRoot_add_one (by decide : (3:ℕ) ≠ 0) (p^4*e^2)
  exact h.le.trans (Nat.pow_le_pow_left (by unfold hyperStep; omega) _)

def shell (k : ℕ) := Finset.Ioc ((k-1)^3) (k^3)

lemma shell_width (hk : 1 ≤ k) : (shell k).card ≤ 3*k^2 := by
  obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le hk
  rw [h,shell,Nat.card_Ioc, Nat.add_sub_cancel_left, Nat.sub_le_iff_le_add]
  ring_nf
  omega

lemma shell_lower (he : e ∈ shell k) : k^3 ≤ 8*e := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp he
  by_cases hk : 2 ≤ k
  · calc
      _ ≤ (2*(k-1))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*(k-1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl.le
  · have : k ≤ 1 := by omega
    have := Nat.pow_le_pow_left this 3
    omega

lemma shell_cover (he : 0 < e) (ht : e ≤ M^3) :
    ∃ k ∈ Finset.Icc 1 M, e ∈ shell k := by
  have hx : ∃ k : ℕ, e ≤ k^3 := ⟨M,ht⟩
  have hh := Nat.find_spec hx
  have h₀ : 0 < Nat.find hx := by
    by_contra! hh'
    have : Nat.find hx = 0 := by omega
    simp [this] at hh
    omega
  refine ⟨Nat.find hx,Finset.mem_Icc.mpr ⟨h₀,Nat.find_min' hx ht⟩,
    Finset.mem_Ioc.mpr ⟨?_,hh⟩⟩
  exact lt_of_not_ge (Nat.find_min hx (Nat.sub_lt h₀ (by decide : 0 < 1)))

lemma shell_ratio (hR : 6*R^3 ≤ p^4*M^6) (he : e ∈ shell k) :
    R*k^2 ≤ 216*M^2*(hyperStep p e + 1) := by
  apply power_reflect (by decide : 0 < 3)
  calc
    _ = R^3 * (k^3)^2 := by ring
    _ ≤ (p^4*M^6)*(8*e)^2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (shell_lower he) _)
    _ = 64*M^6*(p^4*e^2) := by ring
    _ ≤ 64*M^6*(54*(hyperStep p e+1))^3 := Nat.mul_le_mul_left _ (hyperStep_large p e)
    _ = _ := by ring

lemma hyper_boxes (hR : 6*R^3 ≤ p^4*M^6) (he : e ∈ shell k) (hk : k ≤ M) :
    (digitBox 5 R (hyperStep p e)).card * k^10 ≤ 433^5*M^10 := by
  let T := hyperStep p e
  have h₁ : (2*R/(T+1)+1)*k^2 ≤ 433*M^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos T)
    have h₂ := Nat.mul_le_mul_right (k^2) (Nat.mul_div_le (2*R) (T+1))
    have h₃ := Nat.mul_le_mul_right (T+1) (Nat.pow_le_pow_left hk 2)
    have h₄ : R*k^2 ≤ 216*M^2*(T+1) := shell_ratio hR he
    linarith only [h₂,h₃,h₄]
  rw [digitBox_card,show k^10 = (k^2)^5 by ring,←mul_pow]
  exact (Nat.pow_le_pow_left h₁ 5).trans (le_of_eq (by ring))

end TwoMarked.Bidegree
