import FieldTailCutoff
import FieldTailNonsingular

/-!
# Dyadic bins for cubic multiplication pencils

The two order basis lengths are rounded down and then divided by
9K. The three ideal basis lengths are rounded up. This retains all
points, including the three-dimensional family of shears.
-/

noncomputable section
open NumberField Finset TwoMarked.ClassBound
open Filter Topology
open scoped Classical Real
namespace TwoMarked.FieldTail

def digit (x : ℝ) := Nat.log 2 ⌊x⌋₊
def lo (i : ℕ) := (2:ℝ)^i
def hi (i : ℕ) := 2 * lo i

theorem rounded {x : ℝ} (hx : 1 ≤ x) :
    lo (digit x) ≤ x ∧ x ≤ hi (digit x) := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hp := zero_le_one.trans hx
  constructor
  · unfold lo digit
    exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0))
      (Nat.floor_le hp)
  · rw [hi,lo,mul_comm 2,← pow_succ]
    unfold digit
    exact (Nat.lt_floor_add_one _).le.trans (by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊)

lemma lo_mono {x y : ℝ} (h : x ≤ y) :
    lo (digit x) ≤ lo (digit y) := by
  unfold lo digit
  exact pow_le_pow_right₀ (by norm_num) (Nat.log_mono_right (Nat.floor_mono h))

abbrev Tag := Fin 5 → ℕ

def volume (b : Tag) := hi (b 2) * hi (b 3) * hi (b 4)

variable {K A C H : ℝ} {k : Cubic} {i : TwoClasses k.F}

namespace Raw
variable (t : Raw K k i)

def tag : Tag := ![digit t.a,digit t.b,digit t.c,digit t.d,digit t.e]

lemma cost : volume t.tag ≤ 8 * K * √(D k.F) := by
  have h₁ := zero_lt_one.trans_le t.hc
  have h₂ := h₁.trans_le t.hcd
  have h₃ := h₂.trans_le t.hde
  change hi (digit t.c) * hi (digit t.d) * hi (digit t.e) ≤ _
  unfold hi
  calc
    _ ≤ (2*t.c) * (2*t.d) * (2*t.e) := by
      have hp (i : ℕ) : 0 < lo i := by unfold lo; positivity
      exact mul_le_mul
        (mul_le_mul (by gcongr; exact (rounded t.hc).1)
          (by gcongr; exact (rounded (t.hc.trans t.hcd)).1)
          (by have := hp (digit t.d); positivity) (by positivity))
        (by gcongr; exact (rounded ((t.hc.trans t.hcd).trans t.hde)).1)
        (by have := hp (digit t.e); positivity) (by positivity)
    _ = 8 * (t.c*t.d*t.e) := by ring
    _ ≤ _ := by rw [mul_assoc 8 K]; exact mul_le_mul_of_nonneg_left t.h4 (by norm_num)

def roundedShape (hK : 1 ≤ K) (hC : 3000*K^3 ≤ C) :
    Shape C (volume t.tag ^ 2) := by
  have hk := zero_lt_one.trans_le hK
  have hc := t.hc
  have hd := t.hc.trans t.hcd
  have he := hd.trans t.hde
  have hb := t.ha.trans t.hab
  have hc₁ := (rounded hc).2
  have hd₁ := (rounded hd).2
  have he₁ := (rounded he).2
  have hcP := zero_lt_one.trans_le (hc.trans hc₁)
  have hdP := zero_lt_one.trans_le (hd.trans hd₁)
  have heP := zero_lt_one.trans_le (he.trans he₁)
  have haP := zero_lt_one.trans_le (t.ha.trans (rounded t.ha).2)
  obtain ⟨hce,hdd⟩ := t.necessary hk
  refine ⟨lo (digit t.a)/(9*K),lo (digit t.b)/(9*K),hi (digit t.c),hi (digit t.d),
    hi (digit t.e),?_,?_,hc.trans hc₁,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold lo; positivity
  · gcongr; exact lo_mono t.hab
  · unfold hi; gcongr; exact lo_mono t.hcd
  · unfold hi; gcongr; exact lo_mono t.hde
  · have h1 := (rounded t.ha).1
    have h2 := (rounded hb).1
    have ht := zero_lt_one.trans_le t.ha
    have hl : K ≤ (9*K)*(9*K) := by nlinarith
    rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
    calc
      _ ≤ t.a*t.b := mul_le_mul h1 h2 (by unfold lo; positivity) ht.le
      _ ≤ K * (t.c*t.d*t.e) := t.h2.trans (mul_le_mul_of_nonneg_left t.h3 hk.le)
      _ ≤ _ := by
        rw [mul_comm K]
        have := zero_lt_one.trans_le hc
        have := zero_lt_one.trans_le hd
        have := zero_lt_one.trans_le he
        gcongr
  · have ha' := (rounded t.ha).2
    have hb' := (rounded hb).2
    have a₀ : 0 < lo (digit t.a) := by unfold lo; positivity
    have b₀ : 0 < lo (digit t.b) := by unfold lo; positivity
    have hi₁ : 0 < t.a := zero_lt_one.trans_le t.ha
    have hi₂ : 0 < t.b := hi₁.trans_le t.hab
    have hv : hi (digit t.c) * hi (digit t.d) * hi (digit t.e) ≤ 8*K*√(D k.F) := t.cost
    calc
      _ ≤ 8*K*(t.a*t.b) := hv.trans (mul_le_mul_of_nonneg_left t.h1 (by positivity))
      _ ≤ 8*K*(hi (digit t.a)*hi (digit t.b)) := by gcongr
      _ = (2592*K^3) * (lo (digit t.a)/(9*K) * (lo (digit t.b)/(9*K))) := by
        unfold hi
        field_simp
        ring
      _ ≤ _ := by gcongr; exact le_trans (by gcongr; norm_num) hC
  · have h1 : 1 ≤ C := le_trans (by nlinarith [one_le_pow₀ hK (n := 3)]) hC
    exact le_mul_of_one_le_left (sq_nonneg (volume t.tag)) h1
  · rw [div_le_iff₀ (by positivity)]
    refine (rounded hb).1.trans (hce.trans ?_)
    have h1 := zero_lt_one.trans_le hc
    have h2 := zero_lt_one.trans_le he
    rw [mul_assoc K, mul_comm K]
    gcongr
    linarith
  · rw [div_le_iff₀ (by positivity),sq]
    refine (rounded hb).1.trans (hdd.trans ?_)
    have h1 := zero_lt_one.trans_le hd
    rw [mul_assoc K,mul_comm K]
    gcongr
    linarith

def Fits (K : ℝ) (b : Tag) (s : Shape C (volume b ^ 2)) : Prop :=
  s.a = lo (b 0) / (9*K) ∧ s.b = lo (b 1) / (9*K) ∧
  s.c = hi (b 2) ∧ s.d = hi (b 3) ∧ s.e = hi (b 4)

theorem fits_rounded (hK : 1 ≤ K) (hC : 3000*K^3 ≤ C) :
    Fits K t.tag (t.roundedShape hK hC) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem bounds (hK : 1 ≤ K) {s : Shape C (volume t.tag ^ 2)} (hs : Fits K t.tag s) :
    Nonempty (Reduced t.data.frame s) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hs
  have hk := zero_lt_one.trans_le hK
  refine ⟨⟨t.μ,t.nonneg,t.tri,t.scale,?_,t.integral,?_⟩⟩
  · intro j
    refine (t.lengths j).trans ?_
    unfold Shape.length
    rw [hc,hd,he]
    fin_cases j
    · exact (rounded t.hc).2
    · exact (rounded (t.hc.trans t.hcd)).2
    · exact (rounded ((t.hc.trans t.hcd).trans t.hde)).2
  · intro x y
    have h {z : ℝ} (hz : 1 ≤ z) :
        K * t.μ x * t.μ y / z ≤ t.μ x * t.μ y / (9*(lo (digit z)/(9*K))) := by
      have hx := t.nonneg x
      have hy := t.nonneg y
      have hp : 0 < lo (digit z) := by unfold lo; positivity
      calc
        _ ≤ K * t.μ x * t.μ y / lo (digit z) :=
          div_le_div_of_nonneg_left (by positivity) hp (rounded hz).1
        _ = _ := by field_simp
    rw [ha,hb]
    exact ⟨(t.estimate x y).1.trans (h t.ha), (t.estimate x y).2.trans (h (t.ha.trans t.hab))⟩

lemma upper (hA : 1 ≤ A) (hH : 1 ≤ H) (hu : D k.F ≤ A*H^5) :
    √(D k.F) ≤ A * H ^ (5/2:ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact scale_discr hA hH (zero_lt_one.trans_le (one_le_D k.F)) hu
    (by norm_num) (by norm_num) (by norm_num)

theorem bounded (hK : 1 ≤ K) (hA : 1 ≤ A) (hH : 1 ≤ H) (hl : K*A ≤ H)
    (hu : D k.F ≤ A*H^5) (j : Fin 5) :
    t.tag j ≤ digit (H^5) := by
  have hk := zero_lt_one.trans_le hK
  have ha := zero_lt_one.trans_le hA
  have hh := zero_lt_one.trans_le hH
  have hl' : K * √(D k.F) ≤ H^5 := by
    calc
      _ ≤ K*(A * H ^ (5/2:ℝ)) := mul_le_mul_of_nonneg_left (upper hA hH hu) hk.le
      _ ≤ H * H^(5/2:ℝ) := by rw [← mul_assoc]; gcongr
      _ = H ^ (1 + 5/2:ℝ) := by rw [Real.rpow_add hh,Real.rpow_one]
      _ ≤ H ^ (5:ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
      _ = _ := by norm_num
  have hb : t.b ≤ H^5 :=
    (le_mul_of_one_le_left (zero_le_one.trans (t.ha.trans t.hab)) t.ha).trans
      (t.h2.trans hl')
  have he : t.e ≤ H^5 :=
    (le_mul_of_one_le_left (zero_le_one.trans ((t.hc.trans t.hcd).trans t.hde))
      (one_le_mul_of_one_le_of_one_le t.hc (t.hc.trans t.hcd))).trans (t.h4.trans hl')
  have mono {x : ℝ} (hx : x ≤ H^5) : digit x ≤ digit (H^5) :=
    Nat.log_mono_right (Nat.floor_mono hx)
  fin_cases j
  · exact mono (t.hab.trans hb)
  · exact mono hb
  · exact mono (t.hcd.trans (t.hde.trans he))
  · exact mono (t.hde.trans he)
  · exact mono he

end Raw

end TwoMarked.FieldTail
