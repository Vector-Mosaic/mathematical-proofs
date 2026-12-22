import Mathlib

/-!
# An elementary Hasse principle for rational conics

For a projective matrix cocycle the obstruction to descent is a conic,
so there is no need for a global Brauer group computation. This file
proves the local-global implication for the diagonal equation by descent
on the sum of absolute values of its coefficients.
-/

noncomputable section

namespace TwoMarked.Obstruction

section Isotropic
variable {F : Type} [Field F]

/-- A nontrivial solution of the diagonal conic. -/
def Soluble (a b : F) : Prop :=
  ∃ x y z : F, x^2 = a*y^2 + b*z^2 ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)

theorem swap {a b : F} : Soluble a b → Soluble b a := by
  rintro ⟨x,y,z,h,hne⟩
  exact ⟨x,z,y,h.trans (add_comm _ _),by tauto⟩

theorem rescale {a b u : F} (hu : u ≠ 0) : Soluble a (u^2*b) ↔ Soluble a b := by
  constructor
  · rintro ⟨x,y,z,h,hne⟩
    refine ⟨x,y,u*z,?_,?_⟩
    · rw [h]; ring
    · simp [hu]; tauto
  · rintro ⟨x,y,z,h,hne⟩
    refine ⟨x,y,z/u,?_,?_⟩
    · rw [h]; field_simp
    · simp [hu]; tauto

/-- Replace b by c if bc is the norm of t+√a. -/
theorem norm_step {a b c t : F} (hb : b ≠ 0) (hc : c ≠ 0) (he : t^2-a = b*c) :
    Soluble a b → Soluble a c := by
  rintro ⟨x,y,z,h,hne⟩
  refine ⟨t*x-a*y,t*y-x,b*z,?_,?_⟩
  · linear_combination (t^2-a)*h + b*z^2*he
  · by_contra! hzero
    obtain ⟨h1,h2,h3⟩ := hzero
    have hy : y = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hb hc)
      linear_combination h1 + t*h2 - y*he
    rw [hy,mul_zero,zero_sub,neg_eq_zero] at h2
    exact hne.elim (· h2) (fun hn => hn.elim (· hy)
      (fun hnz => hnz ((mul_eq_zero.mp h3).resolve_left hb)))

end Isotropic

section Reduction
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

private lemma integral_of_square {x : ℚ_[p]} (h : ‖x^2‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [norm_pow] at h
  nlinarith

private lemma small_impossible (hp : (p : ℤ) ∣ b) (hp2 : ¬(p : ℤ)^2 ∣ b)
    {X Y : ℚ_[p]} (h : X^2 = a*Y^2 + b) (hy : ‖Y‖ < 1) : False := by
  have h1 : ‖(b : ℚ_[p])‖ < 1 := by
    rw [← PadicInt.norm_intCast_eq_padic_norm]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 hp
  have h2 : ‖X^2‖ < 1 := by
    rw [h]
    apply lt_of_le_of_lt (Padic.nonarchimedean _ _)
    refine max_lt ?_ h1
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (Padic.norm_int_le_one a)).trans_lt
      (by nlinarith [norm_nonneg Y])
  have hx : ‖X‖ < 1 := by rw [norm_pow] at h2; nlinarith
  let x : ℤ_[p] := ⟨X,hx.le⟩
  let y : ℤ_[p] := ⟨Y,hy.le⟩
  have hxy : (b : ℤ_[p]) = x^2-a*y^2 := by
    apply PadicInt.ext
    push_cast
    change (b : ℚ_[p]) = X^2 - a*Y^2
    rw [h]; ring
  apply hp2
  rw [← PadicInt.pow_p_dvd_int_iff (p:=p), hxy]
  exact dvd_sub (pow_dvd_pow_of_dvd ((PadicInt.norm_lt_one_iff_dvd x).1 hx) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((PadicInt.norm_lt_one_iff_dvd y).1 hy) _) _)

lemma root_mod_prime (hp : (p : ℤ) ∣ b) (hp2 : ¬(p : ℤ)^2 ∣ b)
    (sol : Soluble (a : ℚ_[p]) (b : ℚ_[p])) : ∃ t : ZMod p, t^2 = (a : ZMod p) := by
  obtain ⟨x,y,z,h,hn⟩ := sol
  have hyz : ‖z‖ ≤ ‖y‖ := by
    by_contra! hz
    have hz0 := (norm_pos_iff.mp ((norm_nonneg y).trans_lt hz))
    refine small_impossible (p:=p) (a:=a) (X:=x/z) (Y:=y/z) hp hp2 ?_ ?_
    · field_simp
      linear_combination h
    · rw [norm_div,div_lt_one (norm_pos_iff.mpr hz0)]; exact hz
  have hy : y ≠ 0 := by
    intro hy
    rw [hy,norm_zero] at hyz
    have hyz := norm_eq_zero.mp (le_antisymm hyz (norm_nonneg z))
    simp [hy,hyz] at h
    simp [hy,hyz,h] at hn
  have hz : ‖z/y‖ ≤ 1 := by
    rwa [norm_div,div_le_one (norm_pos_iff.mpr hy)]
  have hratio : (x/y)^2 = a + (b : ℚ_[p])*(z/y)^2 := by
    field_simp
    linear_combination h
  have hx : ‖x/y‖ ≤ 1 := by
    apply integral_of_square
    rw [hratio]
    apply le_trans (Padic.nonarchimedean _ _)
    refine max_le (Padic.norm_int_le_one _) ?_
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (Padic.norm_int_le_one b)).trans
      (by nlinarith [norm_nonneg (z/y)])
  let X : ℤ_[p] := ⟨x/y,hx⟩
  let Z : ℤ_[p] := ⟨z/y,hz⟩
  have he : X^2 = a + (b : ℤ_[p])*Z^2 := by
    apply PadicInt.ext
    push_cast
    exact hratio
  refine ⟨PadicInt.toZMod X, ?_⟩
  rw [← map_pow, he,map_add,map_mul,map_intCast,map_intCast,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp,zero_mul,add_zero]

end Reduction


def Locally (a b : ℤ) : Prop :=
  Soluble (a : ℝ) (b : ℝ) ∧
  ∀ p : ℕ, ∀ _ : Fact p.Prime, Soluble (a : ℚ_[p]) (b : ℚ_[p])

theorem root_modulus {a b : ℤ} (hb : Squarefree b.natAbs) (h : Locally a b) :
    ∃ t : ℤ, b ∣ t^2-a ∧ 2*t.natAbs ≤ b.natAbs := by
  have hp {p : ℕ} (p' : p ∈ b.natAbs.primeFactors) := (Nat.mem_primeFactors.mp p').1
  have hr : ∀ p ∈ b.natAbs.primeFactors, ∃ t : ℕ, (t : ZMod p)^2 = a := by
    intro p hp'
    let : Fact p.Prime := ⟨hp hp'⟩
    have h1 : (p : ℤ) ∣ b := Int.ofNat_dvd_left.mpr (Nat.mem_primeFactors.mp hp').2.1
    have h2 : ¬(p : ℤ)^2 ∣ b := by
      rw [sq,← Nat.cast_mul,Int.ofNat_dvd_left]
      exact Nat.squarefree_iff_prime_squarefree.mp hb p (hp hp')
    obtain ⟨v,hv⟩ := root_mod_prime h1 h2 (h.2 p inferInstance)
    exact ⟨v.val,by rwa [ZMod.natCast_zmod_val]⟩
  choose! f hf using hr
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset f id b.natAbs.primeFactors
    (fun _ hi => (hp hi).ne_zero) (fun _ hi _ hj hne => (Nat.coprime_primes (hp hi) (hp hj)).2 hne)
  have hkd : b ∣ (k : ℤ)^2-a := by
    rw [← Int.natAbs_dvd,← Nat.prod_primeFactors_of_squarefree hb,Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime (fun _ hi _ hj hne =>
      ((Nat.coprime_primes (hp hi) (hp hj)).2 hne).isCoprime)
    intro p hmem
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ p).2 (hk p hmem),hf p hmem,sub_self]
  let t := (k : ℤ).bmod b.natAbs
  refine ⟨t,?_,?_⟩
  · have ht := Int.bmod_add_bdiv (k : ℤ) b.natAbs
    change t + ↑b.natAbs * _ = (k : ℤ) at ht
    rw [← Int.natAbs_dvd] at hkd ⊢
    rw [← ht] at hkd
    convert dvd_sub hkd (dvd_mul_right (↑b.natAbs : ℤ)
        ((↑b.natAbs : ℤ) * (k : ℤ).bdiv b.natAbs ^ 2 + 2*t*(k : ℤ).bdiv b.natAbs)) using 1
    ring
  · have hb0 := Nat.pos_of_ne_zero hb.ne_zero
    have h₁ := Int.le_bmod (x := (k : ℤ)) hb0
    have h₂ := Int.bmod_le (x := (k : ℤ)) hb0
    unfold t
    omega

theorem smaller {a b t c : ℤ} (ha : a.natAbs ≤ b.natAbs) (hb : 2 ≤ b.natAbs)
    (ht : 2*t.natAbs ≤ b.natAbs) (he : t^2-a = b*c) : c.natAbs < b.natAbs := by
  have h := Int.natAbs_sub_le (t^2) a
  rw [he,Int.natAbs_mul,Int.natAbs_pow] at h
  have hh := Nat.pow_le_pow_left ht 2
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le b.natAbs)
  nlinarith


private theorem unit_case {a b : ℤ} (ha : a.natAbs ≤ b.natAbs)
    (hb : b.natAbs ≤ 1) (h : Soluble (a : ℝ) (b : ℝ)) :
    Soluble (a : ℚ) (b : ℚ) := by
  by_cases ha0 : a = 0
  · exact ⟨0,1,0,by simp [ha0],by simp⟩
  by_cases hb0 : b = 0
  · exact ⟨0,0,1,by simp [hb0],by simp⟩
  by_cases ha1 : a = 1
  · exact ⟨1,1,0,by simp [ha1],by simp⟩
  by_cases hb1 : b = 1
  · exact ⟨1,0,1,by simp [hb1],by simp⟩
  obtain ⟨x,y,z,h,hne⟩ := h
  rw [show a = -1 by omega,show b = -1 by omega] at h
  norm_num at h
  exfalso
  rcases hne with hx | hy | hz
  · nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y,sq_nonneg z]
  · nlinarith [sq_pos_of_ne_zero hy,sq_nonneg x,sq_nonneg z]
  · nlinarith [sq_pos_of_ne_zero hz,sq_nonneg x,sq_nonneg y]

private theorem oriented {a b : ℤ} (ha : a.natAbs ≤ b.natAbs) (h : Locally a b)
    (ih : ∀ x y : ℤ, x.natAbs+y.natAbs < a.natAbs+b.natAbs →
      Locally x y → Soluble (x : ℚ) (y : ℚ)) :
    Soluble (a : ℚ) (b : ℚ) := by
  by_cases hun : b.natAbs ≤ 1
  · exact unit_case ha hun h.1
  have hb : b ≠ 0 := by omega
  by_cases hsq : Squarefree b.natAbs
  · obtain ⟨t,⟨c,he⟩,ht⟩ := root_modulus hsq h
    by_cases hc : c = 0
    · have ht : t^2 = a := by rw [hc,mul_zero,sub_eq_zero] at he; exact he
      refine ⟨t,1,0,?_,by simp⟩
      simp [← Int.cast_pow, ht]
    have hstep (F : Type) [Field F] [CharZero F] :
        Soluble (a : F) (b : F) ↔ Soluble (a : F) (c : F) := by
      have he' : (t : F)^2-a = b*(c : F) := by exact_mod_cast he
      have hb' := (Int.cast_ne_zero (α:=F)).mpr hb
      have hc' := (Int.cast_ne_zero (α:=F)).mpr hc
      exact ⟨norm_step hb' hc' he',norm_step hc' hb' (he'.trans (mul_comm _ _))⟩
    have hlt := smaller ha (by omega) ht he
    refine (hstep ℚ).mpr (ih a c (by omega)
      ⟨(hstep ℝ).mp h.1,fun p hp => (hstep ℚ_[p]).mp (h.2 p hp)⟩)
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p,hp,hpb⟩ := hsq
    have hpb' : (p : ℤ)^2 ∣ b := by
      rw [sq,← Nat.cast_mul,Int.ofNat_dvd_left]; exact hpb
    obtain ⟨c,he⟩ := hpb'
    have hstep (F : Type) [Field F] [CharZero F] :
        Soluble (a : F) (b : F) ↔ Soluble (a : F) (c : F) := by
      rw [he,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      exact rescale (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hlt : c.natAbs < b.natAbs := by
      have hc : c ≠ 0 := fun e => hb (by rw [he,e,mul_zero])
      rw [he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hc)
        (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0))
    exact (hstep ℚ).mpr (ih a c (by omega)
      ⟨(hstep ℝ).mp h.1,fun p hp' => (hstep ℚ_[p]).mp (h.2 p hp')⟩)

theorem conic_int (a b : ℤ) (h : Locally a b) : Soluble (a : ℚ) (b : ℚ) := by
  by_cases ha : a.natAbs ≤ b.natAbs
  · exact oriented ha h fun x y hxy h' => conic_int x y h'
  · apply swap
    apply oriented (by omega) ⟨swap h.1,fun p hp => swap (h.2 p hp)⟩
    exact fun x y hxy h' => conic_int x y h'
termination_by a.natAbs+b.natAbs
decreasing_by all_goals omega


/-- Clearing denominators absorbs precisely a square in each variable. -/
def clear (a : ℚ) : ℤ := a.num * a.den

lemma clear_iff (F : Type) [Field F] [CharZero F] (a b : ℚ) :
    Soluble (clear a : F) (clear b : F) ↔ Soluble (a : F) (b : F) := by
  have clear_eq (q : ℚ) : (clear q : F) = (q.den : F)^2 * (q : F) := by
    have hq := Nat.cast_ne_zero (R:=F) |>.mpr q.den_ne_zero
    rw [clear,Int.cast_mul,Int.cast_natCast, Rat.cast_def]
    field_simp
  have s₁ : Soluble (clear a : F) (clear b : F) ↔ Soluble (clear a : F) (b : F) := by
    rw [clear_eq b]
    exact rescale (Nat.cast_ne_zero.mpr b.den_ne_zero)
  have s₂ : Soluble (b : F) (clear a : F) ↔ Soluble (b : F) (a : F) := by
    rw [clear_eq a]
    exact rescale (Nat.cast_ne_zero.mpr a.den_ne_zero)
  exact s₁.trans ⟨fun h => swap (s₂.mp (swap h)),fun h => swap (s₂.mpr (swap h))⟩

/-- Local isotropy at all rational places implies rational isotropy,
including the case where a coefficient vanishes. -/
theorem conic (a b : ℚ) (real : Soluble (a : ℝ) (b : ℝ))
    (padic : ∀ p : ℕ, ∀ _ : Fact p.Prime, Soluble (a : ℚ_[p]) (b : ℚ_[p])) :
    Soluble a b := by
  have hy := conic_int (clear a) (clear b)
    ⟨(clear_iff ℝ a b).mpr real,fun p hp => (clear_iff ℚ_[p] a b).mpr (padic p hp)⟩
  simpa only [Rat.cast_id] using (clear_iff ℚ a b).mp hy

end TwoMarked.Obstruction

#print axioms TwoMarked.Obstruction.conic
