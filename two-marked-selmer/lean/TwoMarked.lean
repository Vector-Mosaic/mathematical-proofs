import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The ordered family, its height and two elementary limiting arguments

The cohomological summand is in Selmer. The statements are in Target,
PowerRealStatement and Article. See Verify for the full conclusions.
-/

open Filter Topology
noncomputable section
namespace TwoMarked

/-- The parameters in order are a, b, r, s. They are counted with their multiplicities. -/
abbrev Label := ℤ × ℤ × ℤ × ℤ
def third (x : Label) : ℤ := -x.2.2.1 - x.2.2.2

/-- y²+(aX+b)y=(X-r)(X-s)(X-h) with h=-r-s. -/
def model (x : Label) : WeierstrassCurve ℤ :=
  let r := x.2.2.1
  let s := x.2.2.2
  let h := third x
  ⟨x.1, 0, x.2.1, r*s + r*h + s*h, -(r*s*h)⟩

def box (k : ℕ) := Finset.Icc (-(k : ℤ)) (k : ℤ)
def family (H : ℕ) : Finset Label :=
  (box H ×ˢ box (H^3) ×ˢ box (H^2) ×ˢ box (H^2)).filter
    (fun x => (third x).natAbs ≤ H^2 ∧ (model x).Δ ≠ 0)

lemma mem_box {x : ℤ} {k : ℕ} : x ∈ box k ↔ x.natAbs ≤ k := by
  rw [box, Finset.mem_Icc]
  omega

theorem mem_family {H : ℕ} {x : Label} : x ∈ family H ↔
    x.1.natAbs ≤ H ∧ x.2.1.natAbs ≤ H^3 ∧
    x.2.2.1.natAbs ≤ H^2 ∧ x.2.2.2.natAbs ≤ H^2 ∧
    (third x).natAbs ≤ H^2 ∧ (model x).Δ ≠ 0 := by
  simp only [family, Finset.mem_filter, Finset.mem_product, mem_box, and_assoc]

-- All height constants come from the integral Weierstrass invariants.
lemma delta_upper {H : ℕ} {x : Label} (hx : x ∈ family H) :
    (model x).Δ.natAbs ≤ 3747 * H^12 := by
  obtain ⟨ha,hb,hr,hs,hh,_⟩ := mem_family.mp hx
  have ha₄ : (model x).a₄.natAbs ≤ 3 * H^4 := by
    dsimp [model]
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add_right (Int.natAbs_add_le ..) _ |>.trans ?_)
    simp only [Int.natAbs_mul]
    calc
      _ ≤ H^2 * H^2 + H^2 * H^2 + H^2 * H^2 := by gcongr
      _ = _ := by ring
  have ha₆ : (model x).a₆.natAbs ≤ H^6 := by
    dsimp [model]
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]
    calc
      _ ≤ H^2 * H^2 * H^2 := by gcongr
      _ = _ := by ring
  have ha₁ : (model x).a₁.natAbs ≤ H := ha
  have ha₃ : (model x).a₃.natAbs ≤ H^3 := hb
  have ha₂ : (model x).a₂ = 0 := rfl
  have hb₂ : (model x).b₂.natAbs ≤ H^2 := by
    simpa [WeierstrassCurve.b₂, ha₂, Int.natAbs_pow] using Nat.pow_le_pow_left ha₁ 2
  have hb₄ : (model x).b₄.natAbs ≤ 7 * H^4 := by
    refine (Int.natAbs_add_le ..).trans ?_
    simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
    calc
      _ ≤ 2 * (3 * H^4) + H * H^3 := by gcongr
      _ = _ := by ring
  have hb₆ : (model x).b₆.natAbs ≤ 5 * H^6 := by
    refine (Int.natAbs_add_le ..).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, show (4 : ℤ).natAbs = 4 from rfl]
    calc
      _ ≤ (H^3)^2 + 4 * H^6 := by gcongr
      _ = _ := by ring
  have hb₈ : (model x).b₈.natAbs ≤ 13 * H^8 := by
    simp only [WeierstrassCurve.b₈, ha₂, mul_zero, zero_mul, add_zero]
    refine (Int.natAbs_sub_le ..).trans (Nat.add_le_add_right (Int.natAbs_sub_le ..) _ |>.trans ?_)
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    calc
      _ ≤ H^2 * H^6 + H * H^3 * (3 * H^4) + (3 * H^4)^2 := by gcongr
      _ = _ := by ring
  unfold WeierstrassCurve.Δ
  refine (Int.natAbs_add_le ..).trans (Nat.add_le_add_right (Int.natAbs_sub_le ..) _ |>.trans ?_)
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow,
    show (8 : ℤ).natAbs = 8 from rfl, show (27 : ℤ).natAbs = 27 from rfl,
    show (9 : ℤ).natAbs = 9 from rfl]
  calc
    _ ≤ (H^2)^2 * (13 * H^8) + 8 * (7 * H^4)^3 +
      27 * (5 * H^6)^2 + 9 * H^2 * (7 * H^4) * (5 * H^6) := by gcongr
    _ = _ := by ring

/-- Ordinary counting measure. Lean uses zero for the mean of the empty set. -/
def avg {α : Type} (F : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ F, f x) / (F.card : ℝ)

section Masks

/-- A pointwise comparison suffices even if the masks are unbounded on bad rows.
    Such a row must then be charged the actual loss in b. -/
theorem compareMasks {α : Type} {F : Finset α} (u v b w : α → ℝ) (C : ℝ)
    (h : ∀ x ∈ F, u x ≤ v x ∧ v x ≤ u x + b x + C * w x) :
    avg F u ≤ avg F v ∧ avg F v ≤ avg F u + avg F b + C * avg F w := by
  unfold avg
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x hx => (h x hx).1))
      (by positivity)
  · rw [← mul_div_assoc, ← add_div, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x hx => (h x hx).2))
      (by positivity)

/-- Eventual upper bound with arbitrary slack, so no existence of the ordinary limit
    is assumed. -/
def Upper (s : ℕ → ℝ) (y : ℝ) : Prop :=
  ∀ b > y, ∀ᶠ h in atTop, s h < b

/-- Only the total error bound must go to zero as the cutoff goes to infinity.
    No uniformity in the cutoff is used. -/
theorem removeMasks (u : ℕ → ℝ) (v b w : ℕ → ℕ → ℝ) (A B T C : ℕ → ℝ) (L : ℝ)
    (h : ∀ q, ∀ᶠ n in atTop, u n ≤ v q n ∧ v q n ≤ u n + b q n + C q * w q n)
    (hv : ∀ q, Tendsto (v q) atTop (𝓝 (A q)))
    (hb : ∀ q, Upper (b q) (B q)) (ht : ∀ q, Upper (w q) (T q)) (hc : ∀ q, 0 ≤ C q)
    (ha : Tendsto A atTop (𝓝 L))
    (he : Tendsto (fun q => B q + C q * T q) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hl := ha.sub he
    rw [sub_zero] at hl
    obtain ⟨q,hq⟩ := ((tendsto_order.mp hl).1 r hr).exists
    change r < A q - (B q + C q * T q) at hq
    let d := (A q - (B q + C q * T q) - r) / (C q + 2)
    have hcq := hc q
    have hpos : 0 < C q + 2 := by linarith
    have hd : 0 < d := div_pos (sub_pos.mpr hq) hpos
    have hd' : d * (C q + 2) = A q - (B q + C q * T q) - r :=
      div_mul_cancel₀ _ hpos.ne'
    filter_upwards [h q, (tendsto_order.mp (hv q)).1 (A q - d) (by linarith),
      hb q (B q + d) (by linarith), ht q (T q + d) (by linarith)] with n hh hn hn' hn''
    linarith only [hh.2, hn, hn', mul_le_mul_of_nonneg_left hn''.le hcq, hd']
  · intro r hr
    obtain ⟨q,hq⟩ := ((tendsto_order.mp ha).2 r hr).exists
    filter_upwards [h q, (tendsto_order.mp (hv q)).2 r hq] with n hh hn
    exact hh.1.trans_lt hn

end Masks

lemma mul_avg_card {α : Type} (F : Finset α) (f : α → ℝ) (n : ℝ) :
    ((F.card : ℝ) / n) * avg F f = (∑ x ∈ F, f x) / n := by
  by_cases h : F = ∅
  · simp [h]
  · have hp : (F.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    rw [avg, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hp]

variable (base : ℕ → Finset Label)

/-- The strict nonzero count when the localization has four-element image. -/
def strict (S : Label → ℕ) (x : Label) : ℝ := (S x : ℝ) / 4 - 1

lemma strict_identity (S : Label → ℕ) {F : Finset Label} (hn : F.Nonempty) :
    avg F (fun x => (S x : ℝ)) = 4 + 4 * avg F (strict S) := by
  have h : (F.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hn
  unfold avg strict
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  field_simp
  ring

theorem strict_to_mean (S : Label → ℕ)
    (hs : Tendsto (fun H => avg (base H) (strict S)) atTop (𝓝 2)) :
    Tendsto (fun H => avg (base H) (fun x => (S x : ℝ))) atTop (𝓝 12) := by
  have ht := (hs.const_mul 4).const_add 4
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [(tendsto_order.mp hs).1 0 (by norm_num)] with n hn
  have hne : (base n).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hn
    simp [avg] at hn
  exact (strict_identity S hne).symm

/-- Inputs for a *fixed* good cylinder. The upper estimates on b (the raw
    exceptional loss) and w (true weighted tail) are eventual, with slack. -/
def MaskInputs (S : Label → ℕ) : Prop :=
  ∃ (v b w : ℕ → ℕ → ℝ) (A B T C : ℕ → ℝ),
    (∀ q, ∀ᶠ H in atTop, avg (base H) (strict S) ≤ v q H ∧
       v q H ≤ avg (base H) (strict S) + b q H + C q * w q H) ∧
    (∀ q, Tendsto (v q) atTop (𝓝 (A q))) ∧
    (∀ q, Upper (b q) (B q)) ∧ (∀ q, Upper (w q) (T q)) ∧ (∀ q, 0 ≤ C q) ∧
    Tendsto A atTop (𝓝 2) ∧ Tendsto (fun q => B q + C q * T q) atTop (𝓝 0)

/-- Height in the convention of Bhargava--Ho, without taking a twelfth root. -/
def height (x : Label) : ℕ :=
  max (x.1.natAbs^12) (max (x.2.1.natAbs^4)
    (max (x.2.2.1.natAbs^6) (max (x.2.2.2.natAbs^6) ((third x).natAbs^6))))

theorem mem_height {x : Label} {H : ℕ} :
    x ∈ family H ↔ height x ≤ H^12 ∧ (model x).Δ ≠ 0 := by
  have h₁ : ∀ a : ℕ, a^12 ≤ H^12 ↔ a ≤ H :=
    fun _ => Nat.pow_le_pow_iff_left (by decide)
  have h₃ : ∀ a : ℕ, a^4 ≤ H^12 ↔ a ≤ H^3 := by
    intro a
    calc
      _ ↔ a^4 ≤ (H^3)^4 := by rw [← pow_mul]
      _ ↔ _ := Nat.pow_le_pow_iff_left (by decide)
  have h₂ : ∀ a : ℕ, a^6 ≤ H^12 ↔ a ≤ H^2 := by
    intro a
    calc
      _ ↔ a^6 ≤ (H^2)^6 := by rw [← pow_mul]
      _ ↔ _ := Nat.pow_le_pow_iff_left (by decide)
  simp only [mem_family, height, max_le_iff, h₁, h₃, h₂, and_assoc]

open Classical in
/-- Use the actual height cutoff, with an arbitrary fixed subset of labels.
    For the full family set R = Set.univ. -/
def below (R : Set Label) (N : ℕ) : Finset Label :=
  (family N).filter (fun x => x ∈ R ∧ height x ≤ N)

theorem mem_below {R : Set Label} {N : ℕ} {x : Label} :
    x ∈ below R N ↔ x ∈ R ∧ height x ≤ N ∧ (model x).Δ ≠ 0 := by
  classical
  rw [below, Finset.mem_filter, mem_height]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,
    fun h => ⟨⟨h.2.1.trans (Nat.le_self_pow (by decide) _), h.2.2⟩, h.1, h.2.1⟩⟩

end TwoMarked

#print axioms TwoMarked.delta_upper

#print axioms TwoMarked.compareMasks

#print axioms TwoMarked.mem_below
