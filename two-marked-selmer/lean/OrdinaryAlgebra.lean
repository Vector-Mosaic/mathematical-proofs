import Singular
import Mathlib

/-!
# Exceptional rows of the ordinary-label prime-square sieve

Fix (a,r,s), and let b vary. We factor the discriminant of the quartic Δ(b)
explicitly. A zero row of that discriminant is either an abscissa diagonal
or one of at most eight possible a-values. The same factorization detects
all triple-root reductions, without an upper bound on the prime.
-/

noncomputable section
namespace TwoMarked.Ordinary

def u (r s : ℤ) := r*s + r*(-r-s) + s*(-r-s)
def v (r s : ℤ) := -(r*s*(-r-s))

def discr (a b r s : ℤ) : ℤ := (model (a,b,r,s)).Δ

def quartic {R : Type} [CommRing R] (x y z w t b : R) :=
  x*b^4 + y*b^3 + z*b^2 + w*b + t

def slope {R : Type} [CommRing R] (x y z w b : R) :=
  4*x*b^3 + 3*y*b^2 + 2*z*b + w

def zc (a u v : ℤ) := -30*a^2*u - 216*v
def wc (a u v : ℤ) := a^5*u - 96*u^2*a + 36*a^3*v
def tc (a u v : ℤ) := -a^6*v + a^4*u^2 - 64*u^3 - 432*v^2 + 72*a^2*u*v

def deriv (a b r s : ℤ) :=
  slope (-27) (a^3) (zc a (u r s) (v r s)) (wc a (u r s) (v r s)) b

theorem discr_quartic (a b r s : ℤ) :
    discr a b r s = quartic (-27) (a^3) (zc a (u r s) (v r s))
      (wc a (u r s) (v r s)) (tc a (u r s) (v r s)) b := by
  rw [discr, ← Singular.eval_slice]
  change (Singular.slice a (u r s) (v r s)).eval b = _
  simp [Singular.slice, quartic, zc, wc, tc]
  ring

def invariant {R : Type} [CommRing R] (x y z w t : R) : R :=
  4*(12*x*t - 3*y*w + z^2)^3 - (72*x*z*t + 9*y*z*w - 27*x*w^2 - 27*y^2*t - 2*z^3)^2

def factor (a u v : ℤ) : ℤ := -a^8 - 288*a^4*u + 6912*a^2*v + 6912*u^2
def diagonal (r s : ℤ) : ℤ := (r-s)*(2*r+s)*(r+2*s)
def exceptional (a r s : ℤ) : ℤ := factor a (u r s) (v r s) * diagonal r s

private theorem invariant_zero {R : Type} [CommRing R] (x y z w t b : R)
    (h : quartic x y z w t b = 0) (hd : slope x y z w b = 0) :
    invariant x y z w t = 0 := by
  have hw : w = -(4*x*b^3 + 3*y*b^2 + 2*z*b) := eq_neg_of_add_eq_zero_right hd
  have ht : t = -(x*b^4 + y*b^3 + z*b^2 + w*b) := eq_neg_of_add_eq_zero_right h
  rw [ht, hw]
  unfold invariant
  ring

private theorem invariant_formula (a u v : ℤ) :
    invariant (-27) (a^3) (zc a u v) (wc a u v) (tc a u v) =
      -27 * (factor a u v)^3 * (-4*u^3-27*v^2) := by
  unfold invariant zc wc tc factor
  ring

theorem invariant_row (a r s : ℤ) :
    invariant (-27) (a^3) (zc a (u r s) (v r s)) (wc a (u r s) (v r s))
      (tc a (u r s) (v r s)) = -27 * (factor a (u r s) (v r s))^3 * (diagonal r s)^2 := by
  rw [invariant_formula]
  congr 1
  unfold u v diagonal
  ring

theorem zmod_zero (p : ℕ) (b : ℤ) : (b : ZMod p) = 0 ↔ (p : ℤ) ∣ b := by
  simpa [eq_comm] using (ZMod.intCast_eq_intCast_iff_dvd_sub 0 b p)

theorem not_dvd_27 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : ¬ (p:ℤ) ∣ 27 := by
  rw [Int.natCast_dvd]
  intro h
  have hd : p ∣ 3^3 := h
  exact h3.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd))

/-- A multiple root in the b-coordinate detects an exceptional row modulo p. -/
theorem dvd_exceptional {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {a b r s : ℤ}
    (h : (p:ℤ) ∣ discr a b r s) (hd : (p:ℤ) ∣ deriv a b r s) :
    (p:ℤ) ∣ exceptional a r s := by
  let u' := u r s
  let v' := v r s
  rw [discr_quartic] at h
  have h' := (zmod_zero p _).mpr h
  have hd' := (zmod_zero p _).mpr hd
  unfold quartic at h'
  unfold deriv slope at hd'
  push_cast at h' hd'
  have h0 := invariant_zero (-27 : ZMod p) ((a:ZMod p)^3) (zc a u' v')
    (wc a u' v') (tc a u' v') b h' (by norm_num [slope, u', v'] at hd' ⊢; exact hd')
  have he : (p:ℤ) ∣ -27 * factor a u' v'^3 * diagonal r s^2 := by
    unfold u' v'
    rw [← invariant_row, ← zmod_zero]
    unfold invariant
    push_cast
    norm_num [invariant, u', v'] at h0 ⊢
    exact h0
  have hpr := Nat.prime_iff_prime_int.mp hp
  rcases hpr.dvd_or_dvd he with hf | hg
  · rcases hpr.dvd_or_dvd hf with hbad | hf'
    · exact False.elim (not_dvd_27 hp h3 (Int.dvd_neg.mp hbad))
    · exact dvd_mul_of_dvd_left (hpr.dvd_of_dvd_pow hf') _
  · exact dvd_mul_of_dvd_right (hpr.dvd_of_dvd_pow hg) _

theorem deriv_identity (a b r s : ℤ) :
    1728 * deriv a b r s = -72*a*(model (a,b,r,s)).c₄^2 -
      2*(36*a^3-432*b)*(model (a,b,r,s)).c₆ := by
  simp [deriv, slope, zc, wc, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, model, third, u, v]
  ring

/-- Includes every triple root of the completed cubic at large primes. -/
theorem triple_exceptional {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {a b r s : ℤ}
    (h : (p:ℤ) ∣ discr a b r s) (hc : (p:ℤ) ∣ (model (a,b,r,s)).c₄) :
    (p:ℤ) ∣ exceptional a r s := by
  let E := model (a,b,r,s)
  have hpr := Nat.prime_iff_prime_int.mp hp
  have h6 : (p:ℤ) ∣ E.c₆ := by
    apply hpr.dvd_of_dvd_pow (n := 2)
    rw [show E.c₆^2 = E.c₄^3 - 1728 * E.Δ by linarith only [E.c_relation]]
    exact dvd_sub (dvd_pow hc (by decide)) (dvd_mul_of_dvd_right h _)
  apply dvd_exceptional hp h3 h
  have hd : (p:ℤ) ∣ 1728 * deriv a b r s := by
    rw [deriv_identity]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hc (by decide)) _) (dvd_mul_of_dvd_right h6 _)
  rcases hpr.dvd_or_dvd hd with hk | hgood
  · have hn : p ∣ 12^3 := Int.natCast_dvd.mp hk
    have hn' : p ∣ 2^2 * 3 := hp.dvd_of_dvd_pow hn
    rcases hp.dvd_mul.mp hn' with h2 | h3'
    · have h2' := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h2)
      omega
    · exact False.elim (h3.not_ge (Nat.le_of_dvd (by decide) h3'))
  · exact hgood

end TwoMarked.Ordinary
