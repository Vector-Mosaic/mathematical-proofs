import BidegreeImage

/-!
# Flags lying in a small image plane

The two affine coordinates each satisfy a quadratic with integral
Plücker coefficients. If a quadratic vanished identically, the
Plücker relation would produce an integral rank-one symmetric
2 × 2 matrix giving a short lift of the other factor.
-/

namespace TwoMarked.Bidegree

open Finset Matrix

variable {p B : ℕ} {x y : ℤ} {w : Array4}

lemma small_dvd_zero {u : ℤ} (hu : |u| < (p:ℤ)) (hd : (p:ℤ) ∣ u) : u = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have := Int.natCast_natAbs u
  omega

lemma small_binary_zero (hp : p.Prime) (hB : 4*B^2 < p)
    (hx : Balanced p x) {a c d : ℤ} (ha : |a| ≤ (B:ℤ)) (hd : |d| ≤ (B:ℤ))
    (he : a*d = c^2) (hr : (p:ℤ) ∣ a*x-c) (hs : (p:ℤ) ∣ c*x-d) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have h' : (4:ℤ)*(B:ℤ)^2 < (p:ℤ) := by exact_mod_cast hB
  have hl : (B:ℤ) < p := by nlinarith [show (0:ℤ) < p by exact_mod_cast hp.pos]
  by_cases h₀ : a = 0
  · have hc : c = 0 := by rw [h₀,zero_mul] at he; nlinarith
    refine ⟨h₀,hc,small_dvd_zero (hd.trans_lt hl) ?_⟩
    simpa [hc] using hs
  have hna : ¬(p:ℤ) ∣ a := fun h => h₀ (small_dvd_zero (ha.trans_lt hl) h)
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![a,c;c,d]
  have hu : U.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hm : ∀ i j, U 0 0 * U i j = U i 0 * U 0 j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U,he,pow_two,mul_comm]
  obtain ⟨v,k,hk,_,hv⟩ := symmetric_decompose hu (s:=0) (t:=0) h₀ hm
  have ha' : a = k * v 0 * v 0 := hv 0 0
  have hc' : c = k * v 0 * v 1 := hv 0 1
  have hd' : d = k * v 1 * v 1 := hv 1 1
  rw [ha'] at hna
  have hnv : ¬(p:ℤ) ∣ v 0 := fun h => hna (dvd_mul_of_dvd_right h _)
  have hnk : ¬(p:ℤ) ∣ k * v 0 := fun h => hna (dvd_mul_of_dvd_left h _)
  have hc : (p:ℤ) ∣ v 1 - x*v 0 := by
    apply Or.resolve_left _ hnk
    apply (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
    rw [show k * v 0 * (v 1 - x * v 0) = -(a*x-c) by rw [ha',hc']; ring,dvd_neg]
    exact hr
  have hupper (i : Fin 2) (h : |k * v i * v i| ≤ (B:ℤ)) : v i^2 ≤ (B:ℤ) := by
    rw [mul_assoc, ← pow_two, abs_mul, abs_of_nonneg (sq_nonneg (v i))] at h
    exact (le_mul_of_one_le_left (sq_nonneg _) (Int.one_le_abs hk)).trans h
  rw [ha'] at ha
  rw [hd'] at hd
  have hl' : v 0^2 + v 1^2 ≤ 2 * (B:ℤ) := by linarith [hupper 0 ha, hupper 1 hd]
  have hr' := (hx _ _ hnv hc).trans (pow_le_pow_left₀ (by positivity) hl' 4)
  have hp' : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hpp : (p:ℤ)^2 ≤ (p:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
  nlinarith [pow_lt_pow_left₀ h' (by positivity) (by decide : (2:ℕ) ≠ 0)]

def Xnonzero (w : Array4) : Prop := w 0 1 ≠ 0 ∨ w 1 2 - w 0 3 ≠ 0 ∨ w 2 3 ≠ 0

def Ynonzero (w : Array4) : Prop := w 0 2 ≠ 0 ∨ w 1 2 + w 0 3 ≠ 0 ∨ w 1 3 ≠ 0

lemma skew_detect (hw : Skew w) (hne : ∃ i j, w i j ≠ 0)
    (h01 : w 0 1 = 0) (h02 : w 0 2 = 0) (h03 : w 0 3 = 0)
    (h12 : w 1 2 = 0) (h13 : w 1 3 = 0) (h23 : w 2 3 = 0) : False := by
  obtain ⟨i,j,hij⟩ := hne
  apply hij
  fin_cases i <;> fin_cases j <;>
    simp [diag_zero hw,hw 1 0,hw 2 0,hw 3 0,hw 2 1,hw 3 1,hw 3 2,h01,h02,h03,h12,h13,h23]

lemma quadratics_nonzero (hp : p.Prime) (hB : 4*B^2 < p)
    (hx : Balanced p x) (hy : Balanced p y)
    (hw : planeSize w B) (hi : Incident p w x y) : Xnonzero w ∧ Ynonzero w := by
  obtain ⟨hsk,hpl,hsize,hne⟩ := hw
  obtain ⟨h₁,h₂,h₃⟩ := line_restrict hsk hi
  have h := hpl 0 1 2 3
  constructor
  · unfold Xnonzero
    by_contra! hz
    obtain ⟨h01,h12,h23⟩ := hz
    rw [sub_eq_zero] at h12
    have he : w 0 2 * w 1 3 = w 0 3 ^ 2 := by rw [h01,h12] at h; linarith
    have hr : (p:ℤ) ∣ w 0 2 * y - w 0 3 := by
      rw [←dvd_neg,show -(w 0 2*y-w 0 3) = w 0 1*x-w 0 2*y+w 1 2 by rw [h01,h12]; ring]
      exact h₁
    have hs : (p:ℤ) ∣ w 0 3 * y - w 1 3 := by
      rw [←dvd_neg,show -(w 0 3*y-w 1 3) = w 0 1*(x*y)-w 0 3*y+w 1 3 by rw [h01]; ring]
      exact h₂
    obtain ⟨h02,h03,h13⟩ := small_binary_zero hp hB hy (hsize 0 2) (hsize 1 3) he hr hs
    exact skew_detect hsk hne h01 h02 h03 (h12.trans h03) h13 h23
  · unfold Ynonzero
    by_contra! hz
    obtain ⟨h02,h12,h13⟩ := hz
    have h12' : w 1 2 = -w 0 3 := by omega
    have he : w 0 1 * w 2 3 = w 0 3 ^ 2 := by rw [h02,h12'] at h; linarith
    have hr : (p:ℤ) ∣ w 0 1 * x - w 0 3 := by
      rw [show w 0 1*x-w 0 3 = w 0 1*x-w 0 2*y+w 1 2 by rw [h02,h12']; ring]
      exact h₁
    have hs : (p:ℤ) ∣ w 0 3 * x - w 2 3 := by
      rw [←dvd_neg,show -(w 0 3*x-w 2 3) = w 0 2*(x*y)-w 0 3*x+w 2 3 by rw [h02]; ring]
      exact h₃
    obtain ⟨h01,h03,h23⟩ := small_binary_zero hp hB hx (hsize 0 1) (hsize 2 3) he hr hs
    exact skew_detect hsk hne h01 h02 h03 (by omega) h13 h23

lemma quadratic_eqs (hw : Skew w) (hi : Incident p w x y) :
    (p:ℤ) ∣ w 0 1 * x^2 + (w 1 2 - w 0 3)*x + w 2 3 ∧
    (p:ℤ) ∣ w 0 2 * y^2 - (w 1 2 + w 0 3)*y + w 1 3 := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩ := line_restrict hw hi
  exact ⟨⟨r*x+t, by linear_combination x*hr + ht⟩,⟨s-r*y, by linear_combination hs - y*hr⟩⟩

lemma quadratic_card {K : Type} [Field K] {a b c : K} (S : Finset K)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : ∀ t ∈ S, a*t^2+b*t+c = 0) : S.card ≤ 2 := by
  by_contra! ht
  obtain ⟨t,u,v,ht,hu,hv,htu,htv,huv⟩ := two_lt_card_iff.mp ht
  have he (r : K) (hr : r ∈ S) (hne : t ≠ r) : a*(t+r)+b = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
    linear_combination h t ht - h r hr
  have ha : a = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr huv)
    linear_combination he u hu htu - he v hv htv
  have hb : b = 0 := by simpa [ha] using he u hu htu
  have hc : c = 0 := by simpa [ha,hb] using h t ht
  simp [ha,hb,hc] at hne

lemma small_quadratic_card (hp : p.Prime) {α : Type} (S : Finset α) (f : α → ℤ)
    {a b c : ℤ} (ha : |a| < (p:ℤ)) (hb : |b| < (p:ℤ)) (hc : |c| < (p:ℤ))
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : ∀ t ∈ S, (p:ℤ) ∣ a*f t^2+b*f t+c) :
    (S.image (fun t => (f t : ZMod p))).card ≤ 2 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  apply quadratic_card (a:=(a:ZMod p)) (b:=(b:ZMod p)) (c:=(c:ZMod p))
  · by_contra! hz
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨h₀,h₁,h₂⟩ := hz
    simp [small_dvd_zero ha h₀,small_dvd_zero hb h₁,small_dvd_zero hc h₂] at hne
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h r hr)

/-- A uniform constant suffices; retaining both coordinate projections
separately loses a factor two against the sharp bound. -/
theorem plane_flags (hp : p.Prime) (hB : 4*B^2 < p) (hw : planeSize w B)
    {α : Type} (P : Finset α) (X Y : α → ℤ)
    (hinj : Set.InjOn (fun i => ((X i : ZMod p),(Y i : ZMod p))) ↑P)
    (h : ∀ i ∈ P, Balanced p (X i) ∧ Balanced p (Y i) ∧ Incident p w (X i) (Y i)) :
    P.card ≤ 4 := by
  by_cases hn : P.Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hx,hy,hI⟩ := h i hi
    obtain ⟨h₁,h₂⟩ := quadratics_nonzero hp hB hx hy hw hI
    have hl : 2 * (B:ℤ) < p := by
      have h' : (4:ℤ)*(B:ℤ)^2 < (p:ℤ) := by exact_mod_cast hB
      nlinarith [show (0:ℤ) < p by exact_mod_cast hp.pos]
    have hs (i j : Fin 4) : |w i j| < (p:ℤ) := (hw.2.2.1 i j).trans_lt (by omega)
    have hsub : |w 1 2 - w 0 3| < (p:ℤ) :=
      (abs_sub _ _).trans_lt (by linarith [hw.2.2.1 1 2, hw.2.2.1 0 3])
    have hadd : |-(w 1 2 + w 0 3)| < (p:ℤ) := by
      rw [abs_neg]
      exact (abs_add_le _ _).trans_lt (by linarith [hw.2.2.1 1 2, hw.2.2.1 0 3])
    have hg (t : α) (ht : t ∈ P) := quadratic_eqs hw.1 (h t ht).2.2
    have hu := small_quadratic_card hp P X (hs 0 1) hsub (hs 2 3) h₁
      (fun t ht => (hg t ht).1)
    have hv := small_quadratic_card hp P Y (hs 0 2) hadd (hs 1 3)
      (by simpa only [Ynonzero, Ne, neg_eq_zero] using h₂)
      (fun t ht => by simpa only [sub_eq_add_neg, neg_mul] using (hg t ht).2)
    have hc : P.card ≤ ((P.image fun i => (X i : ZMod p)) ×ˢ
        (P.image fun i => (Y i : ZMod p))).card :=
      card_le_card_of_injOn _ (fun i hi => mem_product.mpr
        ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩) hinj
    rw [card_product] at hc
    exact hc.trans (Nat.mul_le_mul hu hv)
  · simp [not_nonempty_iff_eq_empty.mp hn]

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.plane_flags
