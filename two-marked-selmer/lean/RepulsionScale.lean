import RepulsionChord
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Point-dependent integral scaling

A maximal common scale of the two coefficients and the point is a
divisor of the discriminant. On the resulting model every prime where
the coefficients still admit a scaling has unit abscissa. -/

noncomputable section
namespace TwoMarked.Repulsion
open Component Finset

def Scales (t A B : ℤ) (z : Pair) : Prop :=
  ∃ a b : ℤ, ∃ w : Pair, A = t^4*a ∧ B = t^6*b ∧ z = scale t w

def Reduced (A B : ℤ) (z : Pair) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ Scales p A B z

variable {p : ℕ} {a b A B t : ℤ} {z w : Pair}

lemma Scales.delta (h : Scales t A B z) : t ∣ (short A B).Δ := by
  obtain ⟨a,b,w,rfl,rfl,_⟩ := h
  rw [delta_scale]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _

lemma Scales.trans (ha : A = t^4*a) (hb : B = t^6*b) (hz : z = scale t w)
    (h : Scales p a b w) : Scales (t*p) A B z := by
  obtain ⟨a',b',w',rfl,rfl,rfl⟩ := h
  refine ⟨a',b',w',?_,?_,?_⟩
  · rw [ha,mul_pow,mul_assoc]
  · rw [hb,mul_pow,mul_assoc]
  · rw [hz]
    simp [scale,mul_pow,mul_assoc]

/-- Maximize over the finite set of discriminant divisors. -/
theorem reduced_exists (hd : (short A B).Δ ≠ 0) (z : Pair) :
    ∃ t ∈ (short A B).Δ.natAbs.divisors, ∃ a b : ℤ, ∃ w : Pair,
      A = (t:ℤ)^4*a ∧ B = (t:ℤ)^6*b ∧ z = scale t w ∧ Reduced a b w := by
  classical
  let d := (short A B).Δ.natAbs
  have hd' : d ≠ 0 := (Int.natAbs_pos.mpr hd).ne'
  let f := d.divisors.filter (fun t : ℕ => Scales t A B z)
  have h : f.Nonempty := by
    refine ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hd'⟩,A,B,z,?_⟩⟩
    simp [scale]
  let t := f.max' h
  obtain ⟨ht,a,b,w,ha,hb,hz⟩ := mem_filter.mp (f.max'_mem h)
  refine ⟨t,ht,a,b,w,ha,hb,hz,?_⟩
  intro p hp hsc
  have htp : Scales (↑(t*p:ℕ)) A B z := by
    rw [Nat.cast_mul]
    exact Scales.trans ha hb hz hsc
  have hdiv : t*p ∣ d := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr htp.delta
  have hle : t*p ≤ t := f.le_max' _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hd'⟩,htp⟩)
  have ht₀ : 0 < t := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht).1 (Nat.pos_of_ne_zero hd')
  exact (lt_mul_of_one_lt_right ht₀ hp.one_lt).not_ge hle

private lemma raise_dvd {p x : ℤ} {n : ℕ} (hp : Prime p) (h : p^(n+1) ∣ x^n) :
    p^2 ∣ x := by
  have hx : p ∣ x := hp.dvd_of_dvd_pow ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)
  obtain ⟨z,rfl⟩ := hx
  rw [pow_succ,mul_pow,mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)] at h
  rw [sq]
  exact mul_dvd_mul_left _ (hp.dvd_of_dvd_pow h)

/-- At every nonminimal coefficient pair, the normalized point has
unit abscissa. This includes residue characteristics two and three. -/
theorem Reduced.not_dvd (hr : Reduced A B z) (hz : OnCurve A B z)
    (hp : p.Prime) (ha : (p:ℤ)^4 ∣ A) (hb : (p:ℤ)^6 ∣ B) : ¬(p:ℤ) ∣ z.1 := by
  intro hx
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hy : (p:ℤ)^2 ∣ z.2 := by
    apply raise_dvd (n:=2) hp'
    rw [hz]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hx _) (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans ha) _))
      ((pow_dvd_pow _ (by decide : 3 ≤ 6)).trans hb)
  have hx' : (p:ℤ)^2 ∣ z.1 := by
    apply raise_dvd (n:=3) hp'
    have hy' : (p:ℤ)^4 ∣ z.2^2 := by
      rw [show 4 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hy _
    rw [hz] at hy'
    exact (dvd_add_left (dvd_mul_of_dvd_left ha z.1)).mp
      ((dvd_add_left ((pow_dvd_pow _ (by decide : 4 ≤ 6)).trans hb)).mp hy')
  have hy' : (p:ℤ)^3 ∣ z.2 := by
    apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [← pow_mul,hz]
    exact dvd_add (dvd_add (by rw [show 3*2=2*3 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hx' _)
      (by rw [show 3*2=4+2 by rfl,pow_add]; exact mul_dvd_mul ha hx')) hb
  obtain ⟨a,ha'⟩ := ha
  obtain ⟨b,hb'⟩ := hb
  obtain ⟨x,hx''⟩ := hx'
  obtain ⟨y,hy''⟩ := hy'
  exact hr p hp ⟨a,b,(x,y),ha',hb',Prod.ext hx'' hy''⟩

end TwoMarked.Repulsion
