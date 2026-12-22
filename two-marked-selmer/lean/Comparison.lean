import TwoMarked
import GeometricSieveCount
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp

/-!
# From finite orbit masks to the strict Selmer mean

The integer variable N is the literal naive height. The moving cut is p^d > N,
so beta = 12 / d in the H parameter. All primes and powers are natural numbers.
Finite-window data distinguish true classes from extra orbits admitted by the
finite sieve. The arithmetic claims about these data are parameters.
-/
open Filter Topology
open scoped Classical
noncomputable section
namespace TwoMarked.Comparison

/-- Rounding N^(1/12) upwards costs at most a factor 2^12 in the discriminant bound. -/
theorem height_discr {N : ℕ} {x : Label}
    (hN : 1 ≤ N) (hx : height x ≤ N) (he : (model x).Δ ≠ 0) :
    (model x).Δ.natAbs ≤ (3747 * 2^12) * N := by
  have h : ∃ H : ℕ, N ≤ H^12 := ⟨N, Nat.le_self_pow (by decide) _⟩
  let H := Nat.find h
  have ha : N ≤ H^12 := Nat.find_spec h
  have hb : H^12 ≤ 2^12 * N := by
    by_cases hh : H ≤ 1
    · apply le_trans (Nat.pow_le_pow_left hh 12)
      rw [one_pow]
      omega
    have h0 : H - 1 < H := by omega
    have hl : (H-1)^12 < N := lt_of_not_ge (Nat.find_min h h0)
    calc
      H^12 ≤ (2*(H-1))^12 := Nat.pow_le_pow_left (by omega) _
      _ = 2^12 * (H-1)^12 := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ hl.le
  have hm : x ∈ family H := mem_height.mpr ⟨hx.trans ha, he⟩
  rw [mul_assoc]
  exact (delta_upper hm).trans (Nat.mul_le_mul_left _ hb)

/-- A tail prime for this label in the actual height convention. -/
def Tail (d N : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ N < p^d ∧ p^2 ∣ (model x).Δ.natAbs

def tailWeight (S : Label → ℕ) (d N : ℕ) (x : Label) : ℝ :=
  if Tail d N x then 16 + (S x : ℝ) else 0

/-- A product of distinct prime powers dividing the discriminant divides it. -/
lemma val_prod_dvd (D : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p ^ D.factorization p) ∣ D := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ (fun i _ => Nat.cast_dvd_cast (Nat.ordProj_dvd D i))
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (h p hp) (h q hq)).mpr hpq).pow _ _ |>.isCoprime

/-- Sum the valuations first. Distinctness comes from s being a finite set. -/
theorem large_valuation_sum {d N D : ℕ} {s : Finset ℕ}
    (hN : 1 < N) (hbig : (3747 * 2^12)^d < N)
    (hD : 0 < D) (hbound : D ≤ (3747 * 2^12) * N)
    (hp : ∀ p ∈ s, p.Prime ∧ N < p^d) :
    (∑ p ∈ s, D.factorization p) ≤ d := by
  have hval := Nat.le_of_dvd hD (val_prod_dvd D s (fun p hs => (hp p hs).1))
  have hpow : N^(∑ p ∈ s, D.factorization p) ≤ D^d := by
    calc
      _ = ∏ p ∈ s, N^(D.factorization p) := (Finset.prod_pow_eq_pow_sum ..).symm
      _ ≤ ∏ p ∈ s, (p^(D.factorization p))^d := by
        refine Finset.prod_le_prod (fun p hs => ?_)
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (hp p hs).2.le _
      _ = (∏ p ∈ s, p^(D.factorization p))^d := Finset.prod_pow ..
      _ ≤ _ := Nat.pow_le_pow_left hval _
  have hu : D^d < N^(d+1) := by
    rw [pow_succ, Nat.mul_comm]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hbound _)
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hbig (by positivity)
  by_contra! h
  exact (not_le.mpr (hpow.trans_lt hu)) ((Nat.pow_le_pow_iff_right hN).mpr h)

/-- At ordinary nodes the local multiplicity is one plus half the valuation
    rounded down. The discarded product is at most 2^floor(d/2). -/
theorem multiplicity_bound {d D : ℕ} {s : Finset ℕ}
    (hval : (∑ p ∈ s, D.factorization p) ≤ d) :
    (∏ p ∈ s, (1 + D.factorization p / 2)) ≤ 2^(d/2) := by
  have hh : (∑ p ∈ s, D.factorization p / 2) ≤ d / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)).trans hval
  calc
    _ ≤ ∏ p ∈ s, 2^(D.factorization p / 2) := by
      apply Finset.prod_le_prod
      intro p _
      rw [Nat.add_comm 1]
      exact Nat.lt_two_pow_self
    _ = 2^(∑ p ∈ s, D.factorization p / 2) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hh


/-- Data at one label and one finite cutoff. `raw` contains all integral orbits
    that passed the finite tests. `owner o = none` denotes an orbit that fails
    a later test. `support o` lists the primes of nontrivial multiplicity. -/
structure Window (O C : Type) where
  raw : Finset O
  classes : Finset C
  owner : O → Option C
  support : O → Finset ℕ
  mult : O → ℕ → ℕ
  exceptional : O → ℕ → Prop

namespace Window

variable {O C : Type} (W : Window O C)

def fibre (c : C) : Finset O := W.raw.filter (fun o => W.owner o = some c)

def through (P : ℕ) (o : O) : Finset ℕ := (W.support o).filter (· ≤ P)
def late (P : ℕ) (o : O) : Finset ℕ := (W.support o).filter (fun p => ¬p ≤ P)
def before (P : ℕ) (o : O) : ℕ := ∏ p ∈ W.through P o, W.mult o p
def missing (P : ℕ) (o : O) : ℕ := ∏ p ∈ W.late P o, W.mult o p

/-- Missing a large-prime test can reject an extra orbit, even when the label
    also has genuine orbits. This is a predicate on representatives. -/
def Exc (P : ℕ) (o : O) : Prop := ∃ p : ℕ, p.Prime ∧ P < p ∧ W.exceptional o p

def Small (P d N : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ P < p ∧ p^d ≤ N ∧ p^2 ∣ (model x).Δ.natAbs

def Bad (P d N : ℕ) (x : Label) (o : O) : Prop := W.Exc P o ∨ Small P d N x

/-- Finite masks take inverse multiplicities through P. Summing over a
    complete fibre gives one for the full masks, derived below. -/
def truncated (P : ℕ) (o : O) : ℝ := (W.before P o : ℝ)⁻¹

def full (o : O) : ℝ :=
  ∑ c ∈ W.classes, if W.owner o = some c then ((W.fibre c).card : ℝ)⁻¹ else 0

def retained (P : ℕ) : ℝ := ∑ o ∈ W.raw, W.truncated P o

def badCount (P d N : ℕ) (x : Label) : ℝ :=
  ((W.raw.filter (W.Bad P d N x)).card : ℝ)

/-- The arithmetic data required at a label. The gluing input is a bijection
    with independent local choices. No weighted equality or inequality is assumed. -/
structure Sound (P : ℕ) (x : Label) : Prop where
  supported : ∀ o ∈ W.raw, ∀ p ∈ W.support o, p.Prime ∧ 1 < W.mult o p
  matched : ∀ o ∈ W.raw, ∀ c, W.owner o = some c → c ∈ W.classes
  represented : ∀ c ∈ W.classes, (W.fibre c).Nonempty
  glue : ∀ c ∈ W.classes, ∀ o ∈ W.fibre c, Nonempty
    (↥(W.fibre c) ≃ ((p : ↥(W.support o)) → Fin (W.mult o p)))
  soluble : ∀ o ∈ W.raw, ¬W.Exc P o → ∃ c, W.owner o = some c
  nodal : ∀ o ∈ W.raw, ∀ p ∈ W.support o, P < p → ¬W.exceptional o p →
    W.mult o p = 1 + (model x).Δ.natAbs.factorization p / 2

variable {P d N : ℕ} {x : Label}

theorem sum_full (hs : W.Sound P x) :
    ∑ o ∈ W.raw, W.full o = (W.classes.card : ℝ) := by
  unfold full
  rw [Finset.sum_comm]
  calc
    _ = ∑ _c ∈ W.classes, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h : ((W.fibre c).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr (hs.represented c hc)
      exact mul_inv_cancel₀ h
    _ = _ := by simp

theorem multiplicity (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw) {c : C}
    (hown : W.owner o = some c) :
    (W.fibre c).card = W.before P o * W.missing P o := by
  obtain ⟨eqv⟩ := hs.glue c (hs.matched o ho c hown) o (Finset.mem_filter.mpr ⟨ho,hown⟩)
  have h := Fintype.card_congr eqv
  rw [Fintype.card_coe, Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  rw [before, missing, through, late, Finset.prod_filter_mul_prod_filter_not]
  rw [h]
  exact (Finset.prod_subtype (W.support o) (fun p => Iff.rfl) (W.mult o)).symm

theorem pos_before (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw) :
    0 < W.before P o := by
  exact Finset.prod_pos fun p hp => Nat.zero_lt_of_lt
    (hs.supported o ho p (Finset.mem_filter.mp hp).1).2

theorem pos_missing (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw) :
    0 < W.missing P o := by
  exact Finset.prod_pos fun p hp => Nat.zero_lt_of_lt
    (hs.supported o ho p (Finset.mem_filter.mp hp).1).2

lemma full_nonneg (o : O) : 0 ≤ W.full o := by
  apply Finset.sum_nonneg
  intro c _
  split <;> positivity

theorem rejected {o : O} (h : W.owner o = none) : W.full o = 0 := by
  simp [full,h]

theorem truncated_eq (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw) {c : C}
    (hown : W.owner o = some c) :
    W.truncated P o = (W.missing P o : ℝ) * W.full o := by
  have h : W.full o = ((W.fibre c).card : ℝ)⁻¹ := by
    simp [full, hown, Finset.sum_ite_eq, hs.matched o ho c hown]
  have hp : (W.missing P o : ℝ) ≠ 0 := (Nat.cast_pos.mpr (W.pos_missing hs ho)).ne'
  rw [h, W.multiplicity hs ho hown, Nat.cast_mul, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ hp, one_mul, truncated]

lemma truncated_le_one (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw) :
    W.truncated P o ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast W.pos_before hs ho

theorem full_le_truncated (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw) :
    W.full o ≤ W.truncated P o := by
  cases h : W.owner o with
  | none =>
    rw [W.rejected h, truncated]
    positivity
  | some c =>
    rw [W.truncated_eq hs ho h]
    exact le_mul_of_one_le_left (W.full_nonneg o) (by exact_mod_cast W.pos_missing hs ho)


/-- Every orbit rejected after the cutoff is charged as an exceptional one. -/
theorem rejection_charged (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw)
    (h : W.owner o = none) : W.Exc P o := by
  by_contra he
  obtain ⟨c,hc⟩ := hs.soluble o ho he
  simp [h] at hc

/-- A missing nontrivial local factor outside the raw exceptions forces a
    prime in the label tail. This is the support assertion needed for averaging. -/
theorem late_prime (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw)
    (he : (model x).Δ ≠ 0) (hg : ¬W.Bad P d N x o) {p : ℕ}
    (hp : p ∈ W.late P o) :
    p.Prime ∧ N < p^d ∧ p^2 ∣ (model x).Δ.natAbs ∧
      W.mult o p = 1 + (model x).Δ.natAbs.factorization p / 2 := by
  obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hp
  have hgt : P < p := lt_of_not_ge hp'
  obtain ⟨hprime,hlarge⟩ := hs.supported o ho p hmem
  have hm := hs.nodal o ho p hmem hgt (fun h => hg (.inl ⟨p,hprime,hgt,h⟩))
  have hd : p^2 ∣ (model x).Δ.natAbs := by
    apply (hprime.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr he).ne').mpr
    omega
  exact ⟨hprime,lt_of_not_ge (fun h => hg (.inr ⟨p,hprime,hgt,h,hd⟩)),hd,hm⟩

theorem missing_eq_one (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw)
    (he : (model x).Δ ≠ 0) (hg : ¬W.Bad P d N x o) (ht : ¬Tail d N x) :
    W.missing P o = 1 := by
  have hempty : W.late P o = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h₁,h₂,h₃,_⟩ := W.late_prime hs ho he hg hp
    exact ht ⟨p,h₁,h₂,h₃⟩
  rw [missing,hempty,Finset.prod_empty]

theorem missing_bound (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw)
    (hN : 1 < N) (hbig : (3747 * 2^12)^d < N)
    (hx : height x ≤ N) (he : (model x).Δ ≠ 0) (hg : ¬W.Bad P d N x o) :
    W.missing P o ≤ 2^(d/2) := by
  have hv := large_valuation_sum (s := W.late P o) hN hbig (Int.natAbs_pos.mpr he)
    (height_discr hN.le hx he)
    (fun p hp => ⟨(W.late_prime hs ho he hg hp).1, (W.late_prime hs ho he hg hp).2.1⟩)
  exact le_trans (le_of_eq (Finset.prod_congr rfl
    (fun _ hp => (W.late_prime hs ho he hg hp).2.2.2))) (multiplicity_bound hv)

/-- We may include every member of a genuine fibre in the tail charge.
    On a raw bad orbit the extra allowance is one, regardless of its owner. -/
theorem orbit_bound (hs : W.Sound P x) {o : O} (ho : o ∈ W.raw)
    (hN : 1 < N) (hbig : (3747 * 2^12)^d < N)
    (hx : height x ≤ N) (he : (model x).Δ ≠ 0) :
    W.truncated P o ≤ W.full o + (if W.Bad P d N x o then 1 else 0) +
      (if Tail d N x then (2 : ℝ)^(d/2) else 0) * W.full o := by
  have hu := W.full_nonneg o
  by_cases hb : W.Bad P d N x o
  · rw [ite_eq_left hb]
    have hf : 0 ≤ if Tail d N x then (2 : ℝ)^(d/2) else 0 := by split <;> positivity
    exact (W.truncated_le_one hs ho).trans
      ((le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right (mul_nonneg hf hu)))
  rw [ite_eq_right hb, add_zero]
  obtain ⟨c,hc⟩ := hs.soluble o ho (fun h => hb (.inl h))
  rw [W.truncated_eq hs ho hc]
  by_cases ht : Tail d N x
  · rw [ite_eq_left ht]
    apply le_add_of_nonneg_of_le hu
    apply mul_le_mul_of_nonneg_right _ hu
    exact_mod_cast W.missing_bound hs ho hN hbig hx he hb
  rw [ite_eq_right ht, W.missing_eq_one hs ho he hb ht, Nat.cast_one, one_mul,
      zero_mul, add_zero]

theorem label_bound (S : Label → ℕ) (hs : W.Sound P x)
    (hc : S x = 4 * (W.classes.card + 1))
    (hN : 1 < N) (hbig : (3747 * 2^12)^d < N)
    (hx : height x ≤ N) (he : (model x).Δ ≠ 0) :
    strict S x ≤ W.retained P ∧
    W.retained P ≤ strict S x + W.badCount P d N x +
      (2 : ℝ)^(d/2) * tailWeight S d N x := by
  have hclass : strict S x = (W.classes.card : ℝ) := by
    rw [strict,hc]
    push_cast
    ring
  have hlow := Finset.sum_le_sum (s := W.raw) (fun _ ho => W.full_le_truncated hs ho)
  have hhigh := Finset.sum_le_sum (s := W.raw)
    (fun _ ho => W.orbit_bound hs ho hN hbig hx he)
  rw [W.sum_full hs] at hlow
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    W.sum_full hs, Finset.sum_boole] at hhigh
  rw [hclass]
  refine ⟨hlow, hhigh.trans (add_le_add_right ?_ _)⟩
  unfold tailWeight
  split
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hclass,strict]
    linarith [show (0 : ℝ) ≤ S x by positivity]
  · rw [zero_mul,mul_zero]

end Window


section Sieve

variable {O C : Type}

/-- Normalize every sum by the full number of labels, including labels that do
    not carry any orbit retained by the cutoff. The argument of W is (q,N,x),
    and P q is the cutoff used at step q. -/
def finiteMean (base : ℕ → Finset Label) (P : ℕ → ℕ)
    (W : ℕ → ℕ → Label → Window O C) (q N : ℕ) : ℝ :=
  avg (base N) (fun x => (W q N x).retained (P q))

def badMean (base : ℕ → Finset Label) (d : ℕ) (P : ℕ → ℕ)
    (W : ℕ → ℕ → Label → Window O C) (q N : ℕ) : ℝ :=
  avg (base N) (fun x => (W q N x).badCount (P q) d N x)

def largeMean (base : ℕ → Finset Label) (S : Label → ℕ) (d N : ℕ) : ℝ :=
  avg (base N) (tailWeight S d N)

theorem finiteComparison (base : ℕ → Finset Label) (S : Label → ℕ)
    (d : ℕ) (P : ℕ → ℕ) (W : ℕ → ℕ → Label → Window O C)
    (q N : ℕ) (hN : 1 < N) (hbig : (3747 * 2^12)^d < N)
    (hx : ∀ x ∈ base N, height x ≤ N ∧ (model x).Δ ≠ 0)
    (hwin : ∀ x ∈ base N, (W q N x).Sound (P q) x)
    (hsize : ∀ x ∈ base N, S x = 4 * ((W q N x).classes.card + 1)) :
    avg (base N) (strict S) ≤ finiteMean base P W q N ∧
      finiteMean base P W q N ≤ avg (base N) (strict S) +
        badMean base d P W q N + (2 : ℝ)^(d/2) * largeMean base S d N :=
  compareMasks (F := base N) (strict S) (fun x => (W q N x).retained (P q))
    (fun x => (W q N x).badCount (P q) d N x) (tailWeight S d N) (2^(d/2))
    (fun x h => (W q N x).label_bound S (hwin x h) (hsize x h) hN hbig
      (hx x h).1 (hx x h).2)

/-- The good-cylinder argument with q indexing cutoffs after any fixed
    exceptional primes. The bad error need only have upper bound B q at fixed q.
    The tail limit is required at the single threshold N^(1/d). -/
theorem toMaskInputs (base : ℕ → Finset Label) (S : Label → ℕ)
    (d : ℕ) (P : ℕ → ℕ) (W : ℕ → ℕ → Label → Window O C) (A B : ℕ → ℝ)
    (hx : ∀ N, ∀ x ∈ base N, height x ≤ N ∧ (model x).Δ ≠ 0)
    (hwin : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ base N, (W q N x).Sound (P q) x)
    (hsize : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ base N, S x = 4 * ((W q N x).classes.card + 1))
    (hvol : ∀ q, Tendsto (finiteMean base P W q) atTop (𝓝 (A q)))
    (hbad : ∀ q, Upper (badMean base d P W q) (B q))
    (htail : Tendsto (largeMean base S d) atTop (𝓝 0))
    (ha : Tendsto A atTop (𝓝 2)) (hb : Tendsto B atTop (𝓝 0)) :
    MaskInputs base S := by
  refine ⟨finiteMean base P W, badMean base d P W, fun _ => largeMean base S d,
    A, B, fun _ => 0, fun _ => (2 : ℝ)^(d/2), ?_, hvol, hbad, ?_,
    fun _ => by positivity, ha, ?_⟩
  · intro q
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop ((3747*2^12)^d),
      hwin q, hsize q] with N hN hbig hw hs
    exact finiteComparison base S d P W q N hN hbig (hx N) hw hs
  · exact fun _ => (tendsto_order.mp htail).2
  · simpa only [mul_zero, add_zero] using hb

end Sieve


/-! ## The volume and auxiliary-prime argument -/

/-- Unramified ratio of volumes at p. -/
def g (p : ℕ) : ℝ := (1 - 1 / (p : ℝ)^2)^4

/-- Strict volume after the constant real and ramified factors have cancelled.
    Only used for P beyond all exceptional primes. -/
def volume (P : ℕ) : ℝ := 2 * (Real.pi ^ 2 / 6)^4 * ∏ p ∈ (P+1).primesBelow, g p

private def invSquare : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ)^2
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, one_div, mul_comm]

/-- The limit includes the local factor at every prime through P. -/
theorem volume_limit : Tendsto volume atTop (𝓝 2) := by
  have h : HasSum (fun n => invSquare n) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hz := EulerProduct.eulerProduct_completely_multiplicative (f := invSquare)
    h.summable.norm
  rw [h.tsum_eq] at hz
  have hp := (((hz.inv₀ (by positivity)).pow 4).comp (tendsto_add_atTop_nat 1)).const_mul
    (2 * (Real.pi ^ 2 / 6)^4)
  rw [inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one] at hp
  unfold volume g
  simpa only [invSquare, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Function.comp_def, Finset.prod_inv_distrib, inv_inv, Finset.prod_pow] using hp

theorem g_nonneg (p : ℕ) : 0 ≤ g p := by unfold g; positivity

theorem volume_nonneg (P : ℕ) : 0 ≤ volume P :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ => g_nonneg p)

theorem g_mono {R p : ℕ} (hR : 1 ≤ R) (hp : R ≤ p) : g R ≤ g p := by
  have h : 1 ≤ (R : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
  unfold g
  apply pow_le_pow_left₀
  · exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one h).trans_eq (one_div_one))
  · exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) 2)) _

theorem g_limit : Tendsto g atTop (𝓝 1) := by
  have h := (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_sub 1).pow 4
  unfold g
  simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero] using h

/-- Distinct auxiliary primes, all chosen after fixing n and the lower threshold R. -/
theorem blockExists (n R : ℕ) : ∃ s : Finset ℕ, s.card = n ∧
    ∀ p ∈ s, p.Prime ∧ R ≤ p := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,hm⟩ := ih
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max R (s.sup id + 1))
    have hpn : p ∉ s := by
      intro h
      have ha : p ≤ s.sup id := Finset.le_sup (f := id) h
      omega
    refine ⟨insert p s, by rw [Finset.card_insert_of_notMem hpn, hs], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hb
    · exact ⟨hprime, by omega⟩
    · exact hm q hb


def Auxiliary (R : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, p.Prime ∧ R < p

/-- Weighted volume removed by the requirement of at least one witness,
    subtracted from the full auxiliary volume. -/
def surviving (P : ℕ) (miss : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  volume P * (∏ p ∈ s, g p) - volume P * ∏ p ∈ s, g p * miss p

theorem surviving_bound (P : ℕ) {R : ℕ} {miss : ℕ → ℝ} {s : Finset ℕ}
    (hR : 1 ≤ R) (hpr : ∀ p ∈ s, R ≤ p)
    (hm : ∀ p ∈ s, 0 ≤ miss p ∧ miss p ≤ 125 / 128) :
    volume P * (1 - (125 / 128 : ℝ)^s.card) * (g R)^s.card ≤ surviving P miss s := by
  have ha : (g R)^s.card ≤ ∏ p ∈ s, g p := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (s := s) (f := fun _ => g R) (g := g)
        (fun _ _ => g_nonneg R) (fun p hp => g_mono hR (hpr p hp))
  have hb : ∏ p ∈ s, miss p ≤ (125 / 128 : ℝ)^s.card := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (s := s) (f := miss) (g := fun _ => (125/128 : ℝ))
        (fun p hp => (hm p hp).1) (fun p hp => (hm p hp).2)
  have hx : 0 ≤ 1 - (125 / 128 : ℝ)^s.card :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  calc
    _ ≤ volume P * (1 - ∏ p ∈ s, miss p) * (∏ p ∈ s, g p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (volume_nonneg P))
        ha (pow_nonneg (g_nonneg _) _) (mul_nonneg (volume_nonneg P)
          (hx.trans (sub_le_sub_left hb _)))
    _ = _ := by rw [surviving, Finset.prod_mul_distrib]; ring

/-- No uniform-in-the-modulus estimate is used. Given b below the target,
    first choose the size n, then the threshold M, then a single fixed block. -/
theorem witness_block (P R : ℕ) (miss : ℕ → ℝ)
    (hm : ∀ p : ℕ, p.Prime → R < p → 0 ≤ miss p ∧ miss p ≤ 125 / 128)
    {b : ℝ} (hb : b < volume P) :
    ∃ s, Auxiliary R s ∧ b < surviving P miss s := by
  have hn := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 125/128) (by norm_num)).const_sub 1).const_mul (volume P)
  rw [sub_zero, mul_one] at hn
  obtain ⟨n,hnb⟩ := ((tendsto_order.mp hn).1 b hb).exists
  have hu := (g_limit.pow n).const_mul (volume P * (1 - (125 / 128 : ℝ)^n))
  rw [one_pow, mul_one] at hu
  obtain ⟨M,hM,hMb⟩ := ((eventually_gt_atTop R).and ((tendsto_order.mp hu).1 b hnb)).exists
  obtain ⟨s,hn,hs⟩ := blockExists n M
  have haux : Auxiliary R s := fun p hp => ⟨(hs p hp).1, hM.trans_le (hs p hp).2⟩
  refine ⟨s, haux, lt_of_lt_of_le ?_ (surviving_bound P (R := M) (s := s) (by omega)
    (fun p hp => (hs p hp).2) (fun p hp => hm p (haux p hp).1 (haux p hp).2))⟩
  rw [hn]
  exact hMb


/-! ## Passage from fixed congruence counts to weights -/

open MeasureTheory

/-- The code at resolution n records a finite residue class. Refinement
    need not be nested, but the cell of x must eventually fit in any
    prescribed neighborhood of x. -/
structure Partitions (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] where
  arity : ℕ → ℕ
  code : ∀ n, Ω → Fin (arity n)
  meas : ∀ n, Measurable (code n)
  shrink : ∀ x : Ω, ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y, code n y = code n x → y ∈ U

namespace Partitions

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] (D : Partitions Ω)

def residue (n : ℕ) (i : Fin (D.arity n)) : Set Ω := D.code n ⁻¹' {i}

theorem measurable_residue (n : ℕ) (i : Fin (D.arity n)) : MeasurableSet (D.residue n i) :=
  (measurableSet_singleton i).preimage (D.meas n)

def Counts (μ : Measure Ω) (ν : ℕ → Measure Ω) : Prop :=
  ∀ n i, Tendsto (fun N => (ν N).real (D.residue n i)) atTop (𝓝 (μ.real (D.residue n i)))

theorem integral_test (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ) (u : Fin (D.arity n) → ℝ) :
    (∫ x, u (D.code n x) ∂μ) = ∑ i, μ.real (D.residue n i) * u i := by
  let r (i : Fin (D.arity n)) := (D.residue n i).indicator (fun _ => u i)
  have h (x : Ω) : u (D.code n x) = ∑ i, r i x := by
    simp [r, residue, Set.indicator, Finset.sum_ite_eq]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => (integrable_const (u i)).indicator
    (D.measurable_residue n i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (D.measurable_residue n i), setIntegral_const, smul_eq_mul]

variable {μ : Measure Ω} {ν : ℕ → Measure Ω} [IsFiniteMeasure μ] [∀ N, IsFiniteMeasure (ν N)]

theorem test_limit (hc : D.Counts μ ν) (n : ℕ) (u : Fin (D.arity n) → ℝ) :
    Tendsto (fun N => ∫ x, u (D.code n x) ∂ν N) atTop (𝓝 (∫ x, u (D.code n x) ∂μ)) := by
  simp_rw [D.integral_test]
  exact tendsto_finsetSum _ fun i _ => (hc n i).mul_const (u i)

def lower (w : Ω → ℝ) (n : ℕ) (i : Fin (D.arity n)) : ℝ :=
  sInf (w '' D.residue n i)

variable {w : Ω → ℝ}

theorem lower_bounds (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (n : ℕ) (x : Ω) :
    0 ≤ D.lower w n (D.code n x) ∧ D.lower w n (D.code n x) ≤ w x := by
  have h : w x ∈ w '' D.residue n (D.code n x) := ⟨x,rfl,rfl⟩
  have h0 : ∀ b ∈ w '' D.residue n (D.code n x), 0 ≤ b := by
    rintro _ ⟨y,_,rfl⟩
    exact (hb y).1
  exact ⟨le_csInf ⟨_,h⟩ h0, csInf_le ⟨0,h0⟩ h⟩

theorem lower_converges (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (x : Ω) (h : ContinuousAt w x) :
    Tendsto (fun n => D.lower w n (D.code n x)) atTop (𝓝 (w x)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hbx
    obtain ⟨r,hr,hrx⟩ := exists_between hbx
    filter_upwards [D.shrink x (w ⁻¹' Set.Ioi r) (h (Ioi_mem_nhds hrx))] with n hn
    refine hr.trans_le (le_csInf ⟨w x, x, rfl, rfl⟩ ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact le_of_lt (hn y hy : r < w y)
  · intro b hxb
    exact Eventually.of_forall fun n => ((D.lower_bounds hb n x).2.trans_lt hxb)

theorem lower_limit (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (ha : ∀ᵐ x ∂μ, ContinuousAt w x) :
    Tendsto (fun n => ∫ x, D.lower w n (D.code n x) ∂μ) atTop (𝓝 (∫ x, w x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((measurable_of_countable (D.lower w n)).comp (D.meas n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
    (ha.mono fun x hx => D.lower_converges hb x hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.lower_bounds hb n x).1]
  exact (D.lower_bounds hb n x).2.trans (hb x).2


omit [TopologicalSpace Ω] in
theorem integrable_weight (hw : Measurable w) (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    Integrable w μ := by
  refine (integrable_const (1 : ℝ)).mono' hw.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

theorem eventually_lower (hc : D.Counts μ ν) (hw : Measurable w)
    (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (ha : ∀ᵐ x ∂μ, ContinuousAt w x)
    (b : ℝ) (hl : b < ∫ x, w x ∂μ) :
    ∀ᶠ N in atTop, b < ∫ x, w x ∂ν N := by
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (D.lower_limit hb ha)).1 b hl).exists
  filter_upwards [(tendsto_order.mp (D.test_limit hc n (D.lower w n))).1 b hn] with N hN
  apply hN.trans_le
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => (D.lower_bounds hb n x).1)
    (integrable_weight hw hb) (Eventually.of_forall fun x => (D.lower_bounds hb n x).2)

/-- A.e. continuity transfers counts from fixed residue predicates.
    The upper bound applies the lower bound to the complementary weight. -/
theorem weighted_limit (hc : D.Counts μ ν) (hw : Measurable w)
    (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (ha : ∀ᵐ x ∂μ, ContinuousAt w x) :
    Tendsto (fun N => ∫ x, w x ∂ν N) atTop (𝓝 (∫ x, w x ∂μ)) := by
  apply tendsto_order.mpr
  refine ⟨D.eventually_lower hc hw hb ha, ?_⟩
  intro b h
  obtain ⟨r,hr,hrb⟩ := exists_between h
  have h1 := D.test_limit hc 0 (fun _ => 1)
  have hlo : (∫ _x : Ω, (1 : ℝ) ∂μ) - r < ∫ x, 1 - w x ∂μ := by
    rw [integral_sub (integrable_const _) (integrable_weight hw hb)]
    exact sub_lt_sub_left hr _
  have hup : ∀ᶠ N in atTop, (∫ _x : Ω, (1 : ℝ) ∂ν N) < (∫ _x : Ω, (1 : ℝ) ∂μ) + (b-r) :=
    (tendsto_order.mp h1).2 _ (lt_add_of_pos_right _ (sub_pos.mpr hrb))
  have hlo' := D.eventually_lower hc (w := fun x => 1 - w x) (measurable_const.sub hw)
    (fun x => ⟨sub_nonneg.mpr (hb x).2, sub_le_self _ (hb x).1⟩)
    (ha.mono fun _ hx => continuousAt_const.sub hx) _ hlo
  filter_upwards [hup, hlo'] with N hN he
  rw [integral_sub (integrable_const _) (integrable_weight hw hb)] at he
  linarith

end Partitions

/-- Fixed-modulus main-body input. μ contains real and normalization factors.
    The measures ν N carry normalized tensor counts, including reducibles.
    The convergence input is only on individual residue cells. -/
def FixedCounts (f : ℕ → ℝ) (A : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : TopologicalSpace Ω) (_ : MeasurableSpace Ω) (D : Partitions Ω)
      (μ : Measure Ω) (ν : ℕ → Measure Ω) (w : Ω → ℝ),
    IsFiniteMeasure μ ∧ (∀ N, IsFiniteMeasure (ν N)) ∧ D.Counts μ ν ∧
    Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ᵐ x ∂μ, ContinuousAt w x) ∧
    (∀ᶠ N in atTop, f N = ∫ x, w x ∂ν N) ∧ (∫ x, w x ∂μ) = A

theorem FixedCounts.tendsto {f : ℕ → ℝ} {A : ℝ} (h : FixedCounts f A) :
    Tendsto f atTop (𝓝 A) := by
  obtain ⟨_,_,_,D,_,_,_,_,_,hc,hw,hb,ha,hf,rfl⟩ := h
  exact (D.weighted_limit hc hw hb ha).congr' (Eventually.mono hf fun _ he => he.symm)


/-! ## Reducible tensors and the witness squeeze -/

/-- Consequence of the finite split-label count. It suffices that a fraction
    3/4 of the split subset supplies a witness. -/
theorem split_miss {p k : ℕ} (hp : 0 < p) (hk : p^4 ≤ 32 * k)
    {m : ℝ} (hm : 3 * (k : ℝ) ≤ 4 * (p : ℝ)^4 * (1 - m)) : m ≤ 125/128 := by
  have h : (p : ℝ)^4 ≤ 32 * (k : ℝ) := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (p : ℝ)^4 by positivity)
  linarith

structure Valid {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ) : Prop where
  meas : Measurable w
  bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1
  cont : ∀ᵐ x ∂μ, ContinuousAt w x

namespace Valid

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}

theorem mul {u v : Ω → ℝ} (hu : Valid μ u) (hv : Valid μ v) :
    Valid μ (fun x => u x * v x) := by
  refine ⟨hu.meas.mul hv.meas, fun x => ⟨mul_nonneg (hu.bounds x).1 (hv.bounds x).1, ?_⟩,
    (hu.cont.and hv.cont).mono fun _ h => h.1.mul h.2⟩
  exact (mul_le_of_le_one_right (hu.bounds x).1 (hv.bounds x).2).trans (hu.bounds x).2

theorem prod {s : Finset ℕ} {u : ℕ → Ω → ℝ}
    (h : ∀ p ∈ s, Valid μ (u p)) : Valid μ (fun x => ∏ p ∈ s, u p x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩,
      Eventually.of_forall fun _ => continuousAt_const⟩
  | @insert p s hp ih =>
    simp_rw [Finset.prod_insert hp]
    exact (h p (Finset.mem_insert_self p s)).mul
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

theorem integrable {ν : Measure Ω} [IsFiniteMeasure ν] {w : Ω → ℝ} (hw : Valid μ w) :
    Integrable w ν := Partitions.integrable_weight hw.meas hw.bounds

end Valid

/-- A common counting space for all auxiliary blocks at a fixed cutoff.
    Base includes fixed solubility, strictness and finite multiplicity factors.
    A local weight vanishes on insoluble tensors. The measures emp N describe
    the main body including reducible tensors before the weights are applied. -/
structure Body (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] where
  parts : Partitions Ω
  mass : Measure Ω
  emp : ℕ → Measure Ω
  base : Ω → ℝ
  factor : ℕ → Ω → ℝ
  hit : ℕ → Set Ω
  irred : ℕ → Set Ω
  miss : ℕ → ℝ
  bound : ℕ
  cusp : ℕ → ℝ

namespace Body

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] (D : Body Ω)

def absent (p : ℕ) (x : Ω) : ℝ := if x ∈ D.hit p then 0 else D.factor p x

def all (s : Finset ℕ) (x : Ω) : ℝ := D.base x * ∏ p ∈ s, D.factor p x
def noneHit (s : Finset ℕ) (x : Ω) : ℝ := D.base x * ∏ p ∈ s, D.absent p x

def selected (N : ℕ) : Ω → ℝ := (D.irred N).indicator D.base

/-- Arithmetic and geometric inputs for the fixed-cutoff count. No limit
    theorem for a weighted count occurs in these hypotheses. -/
structure Sound (P : ℕ) (f : ℕ → ℝ) : Prop where
  beyond : P ≤ D.bound
  finite : IsFiniteMeasure D.mass
  finiteN : ∀ N, IsFiniteMeasure (D.emp N)
  counts : D.parts.Counts D.mass D.emp
  base_ok : Valid D.mass D.base
  aux_ok : ∀ p : ℕ, p.Prime → D.bound < p →
    Valid D.mass (D.factor p) ∧ Valid D.mass (D.absent p)
  avoid : ∀ p : ℕ, p.Prime → D.bound < p → 0 ≤ D.miss p ∧ D.miss p ≤ 125/128
  integral : ∀ s, Auxiliary D.bound s →
    (∫ x, D.all s x ∂D.mass) = volume P * ∏ p ∈ s, g p
  missing : ∀ s, Auxiliary D.bound s →
    (∫ x, D.noneHit s x ∂D.mass) = volume P * ∏ p ∈ s, g p * D.miss p
  irred_meas : ∀ N, MeasurableSet (D.irred N)
  forces : ∀ N, ∀ᵐ x ∂D.emp N, 0 < D.base x →
    ∀ p : ℕ, p.Prime → D.bound < p → x ∈ D.hit p → x ∈ D.irred N
  split : ∀ᶠ N in atTop, f N = (∫ x, D.selected N x ∂D.emp N) + D.cusp N
  cusp_nonneg : ∀ N, 0 ≤ D.cusp N
  cusp_limit : Tendsto D.cusp atTop (𝓝 0)


variable {P : ℕ} {f : ℕ → ℝ} {s : Finset ℕ}

theorem block_valid (hd : D.Sound P f) (hs : Auxiliary D.bound s) :
    Valid D.mass (D.all s) ∧ Valid D.mass (D.noneHit s) := by
  exact ⟨hd.base_ok.mul (Valid.prod fun p hp => (hd.aux_ok p (hs p hp).1 (hs p hp).2).1),
    hd.base_ok.mul (Valid.prod fun p hp => (hd.aux_ok p (hs p hp).1 (hs p hp).2).2)⟩

theorem selected_integrable (hd : D.Sound P f) (N : ℕ) :
    Integrable (D.selected N) (D.emp N) := by
  let := hd.finiteN N
  exact hd.base_ok.integrable.indicator (hd.irred_meas N)

/-- On every reducible tensor of positive mass, the all-soluble and
    no-witness weights coincide. On irreducibles their difference is bounded
    by the original weight through P. -/
theorem pointwise (hd : D.Sound P f) (hs : Auxiliary D.bound s) (N : ℕ) :
    ∀ᵐ x ∂D.emp N, D.all s x - D.noneHit s x ≤ D.selected N x := by
  filter_upwards [hd.forces N] with x hx
  by_cases hir : x ∈ D.irred N
  · rw [selected, Set.indicator_of_mem hir]
    have hu := (Valid.prod (u := D.factor)
      (fun p hp => (hd.aux_ok p (hs p hp).1 (hs p hp).2).1)).bounds x
    exact (sub_le_self _ (((D.block_valid hd hs).2.bounds x).1)).trans
      (mul_le_of_le_one_right (hd.base_ok.bounds x).1 hu.2)
  · rw [selected, Set.indicator_of_notMem hir]
    rcases (hd.base_ok.bounds x).1.eq_or_lt with hz | hpos
    · simp [all, noneHit, ← hz]
    · have ht : ∏ p ∈ s, D.absent p x = ∏ p ∈ s, D.factor p x := by
        apply Finset.prod_congr rfl
        intro p hp
        exact ite_eq_right (fun h => hir (hx hpos p (hs p hp).1 (hs p hp).2 h))
      rw [all, noneHit, ht, sub_self]

theorem lower (hd : D.Sound P f) (hs : Auxiliary D.bound s) :
    ∀ᶠ N in atTop, (∫ x, D.all s x ∂D.emp N) - (∫ x, D.noneHit s x ∂D.emp N) ≤ f N := by
  let := hd.finiteN
  obtain ⟨ha,hb⟩ := D.block_valid hd hs
  filter_upwards [hd.split] with N hn
  rw [hn, ← integral_sub ha.integrable hb.integrable]
  exact (integral_mono_ae (ha.integrable.sub hb.integrable) (D.selected_integrable hd N)
    (D.pointwise hd hs N)).trans (le_add_of_nonneg_right (hd.cusp_nonneg N))

theorem upper (hd : D.Sound P f) :
    ∀ᶠ N in atTop, f N ≤ (∫ x, D.all ∅ x ∂D.emp N) + D.cusp N := by
  let := hd.finiteN
  filter_upwards [hd.split] with N hn
  rw [hn]
  have h : D.all ∅ = D.base := by ext x; simp [all]
  rw [h]
  refine add_le_add_left (integral_mono (D.selected_integrable hd N) hd.base_ok.integrable ?_) _
  intro x
  exact Set.indicator_le_self' (fun _ _ => (hd.base_ok.bounds _).1) x

/-- The all-soluble minus no-witness count at each fixed block has the
    predicted mass. Here only the two fixed weight functions enter the limit. -/
theorem block_limit (hd : D.Sound P f) (hs : Auxiliary D.bound s) :
    Tendsto (fun N => (∫ x, D.all s x ∂D.emp N) - (∫ x, D.noneHit s x ∂D.emp N))
      atTop (𝓝 (surviving P D.miss s)) := by
  let := hd.finite
  let := hd.finiteN
  obtain ⟨ha,hb⟩ := D.block_valid hd hs
  rw [surviving, ← hd.integral s hs, ← hd.missing s hs]
  exact (D.parts.weighted_limit hd.counts ha.meas ha.bounds ha.cont).sub
    (D.parts.weighted_limit hd.counts hb.meas hb.bounds hb.cont)

/-- Fix P first. Choose a single auxiliary block for each lower threshold.
    There is no growing-modulus uniformity assumption. -/
theorem finite_limit (hd : D.Sound P f) : Tendsto f atTop (𝓝 (volume P)) := by
  let := hd.finite
  let := hd.finiteN
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨s,hs,h⟩ := witness_block P D.bound D.miss hd.avoid hb
    filter_upwards [(tendsto_order.mp (D.block_limit hd hs)).1 b h, D.lower hd hs]
      with N hn hl
    exact hn.trans_le hl
  · intro b hb
    have hs : Auxiliary D.bound ∅ := by simp [Auxiliary]
    have ha := (D.block_valid hd hs).1
    have ht := (D.parts.weighted_limit hd.counts ha.meas ha.bounds ha.cont).add hd.cusp_limit
    rw [hd.integral ∅ hs, Finset.prod_empty, mul_one, add_zero] at ht
    filter_upwards [(tendsto_order.mp ht).2 b hb, D.upper hd] with N hn hu
    exact hu.trans_lt hn

end Body


/-- Each fixed finite sieve is witnessed by a single main-body counting
    space before any auxiliary conditions are imposed. -/
def WitnessInputs (P : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : TopologicalSpace Ω) (_ : MeasurableSpace Ω) (D : Body Ω), D.Sound P f

theorem WitnessInputs.tendsto {P : ℕ} {f : ℕ → ℝ} (hw : WitnessInputs P f) :
    Tendsto f atTop (𝓝 (volume P)) := by
  obtain ⟨_,_,_,D,hd⟩ := hw
  exact D.finite_limit hd

/-- The good-cylinder sieve from individual residue counts, local volume
    and fibre data, a geometric exceptional estimate O(1/P) + o(1), and
    the weighted square tail above a single power of N. -/
theorem toMaskInputsOfWitness {O C : Type} (base : ℕ → Finset Label) (S : Label → ℕ)
    (d : ℕ) (P : ℕ → ℕ) (W : ℕ → ℕ → Label → Window O C)
    (hx : ∀ N, ∀ x ∈ base N, height x ≤ N ∧ (model x).Δ ≠ 0)
    (hwin : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ base N, (W q N x).Sound (P q) x)
    (hsize : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ base N, S x = 4 * ((W q N x).classes.card + 1))
    (hvol : ∀ q, WitnessInputs (P q) (finiteMean base P W q))
    (hbad : ∃ K : ℝ, ∀ q, Upper (badMean base d P W q) (K / (P q : ℝ)))
    (htail : Tendsto (largeMean base S d) atTop (𝓝 0))
    (hP : Tendsto P atTop atTop) :
    MaskInputs base S := by
  obtain ⟨K,hK⟩ := hbad
  refine toMaskInputs base S d P W (volume ∘ P) (fun q => K / (P q : ℝ))
    hx hwin hsize (fun q => (hvol q).tendsto) hK htail (volume_limit.comp hP) ?_
  simpa only [Function.comp_def, ← mul_div_assoc, mul_one, mul_zero] using
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hP).const_mul K


/-! ## The moving short-prime sum -/

/-- The threshold is exactly p^d ≤ N. -/
def short (P d N : ℕ) : Finset ℕ :=
  (Finset.Ioc P (Nat.nthRoot d N)).filter Nat.Prime

theorem mem_short {P d N p : ℕ} (hd : 0 < d) :
    p ∈ short P d N ↔ p.Prime ∧ P < p ∧ p^d ≤ N := by
  rw [short, Finset.mem_filter, Finset.mem_Ioc, Nat.le_nthRoot_iff hd.ne']
  tauto

namespace Window
variable {O C : Type} (W : Window O C)

/-- A reduction outside the short-prime range. -/
def far (d N : ℕ) (o : O) : Prop :=
  ∃ p : ℕ, p.Prime ∧ N < p^d ∧ W.exceptional o p

/-- u is the fraction of the orbit accounted for by main-body counting.
    Charge the complementary mass (the cusp) once. A far exception is
    charged in full. -/
def residueRemainder (d N : ℕ) (u : O → ℝ) (o : O) : ℝ :=
  if W.far d N o then 1 else 1 - u o

def residueCost (p : ℕ) (x : Label) (u : O → ℝ) (o : O) : ℝ :=
  if W.exceptional o p ∨ p^2 ∣ (model x).Δ.natAbs then u o else 0

theorem residue_union {P d N : ℕ} (x : Label) (hd : 0 < d)
    (u : O → ℝ) (hu : ∀ o ∈ W.raw, 0 ≤ u o ∧ u o ≤ 1) :
    W.badCount P d N x ≤ (∑ o ∈ W.raw, W.residueRemainder d N u o) +
      ∑ p ∈ short P d N, ∑ o ∈ W.raw, W.residueCost p x u o := by
  rw [Finset.sum_comm (s := short P d N), ← Finset.sum_add_distrib, badCount,
      ← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro o ho
  have hr (p : ℕ) : 0 ≤ W.residueCost p x u o := by
    unfold residueCost
    split
    · exact (hu o ho).1
    · exact le_rfl
  have hz := Finset.sum_nonneg (s := short P d N) (fun p _ => hr p)
  by_cases hfar : W.far d N o
  · rw [residueRemainder, ite_eq_left hfar]
    split
    · exact le_add_of_nonneg_right hz
    · exact add_nonneg zero_le_one hz
  rw [residueRemainder, ite_eq_right hfar]
  split
  next h =>
    have he : ∃ p ∈ short P d N, W.exceptional o p ∨ p^2 ∣ (model x).Δ.natAbs := by
      rcases h with ⟨p,hp,hP,hz⟩ | ⟨p,hp,hP,hn,hz⟩
      · have hn : p^d ≤ N := le_of_not_gt fun ht => hfar ⟨p,hp,ht,hz⟩
        exact ⟨p,(mem_short hd).mpr ⟨hp,hP,hn⟩, Or.inl hz⟩
      · exact ⟨p,(mem_short hd).mpr ⟨hp,hP,hn⟩, Or.inr hz⟩
    obtain ⟨p,hp,hh⟩ := he
    have ht := Finset.single_le_sum (f := fun p => W.residueCost p x u o) (fun p _ => hr p) hp
    rw [residueCost, ite_eq_left hh] at ht
    linarith only [ht]
  next => exact add_nonneg (sub_nonneg.mpr (hu o ho).2) hz

end Window


/-- Normalized cost bound at one prime for the two exceptional residue tests.
    The second term is the fixed residue estimate at modulus p². -/
def costBound (N p : ℕ) : ℝ :=
  1 / (p : ℝ)^2 + (p : ℝ)^2 / (N : ℝ)^(1/24 : ℝ)

lemma inverse_short {P : ℕ} (d N : ℕ) (hP : 0 < P) :
    ∑ p ∈ short P d N, 1 / (p : ℝ)^2 ≤ 1 / (P : ℝ) := by
  let m := Nat.nthRoot d N
  apply le_trans (b := ∑ p ∈ Finset.Ioc P m, 1 / (p : ℝ)^2)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  rw [← Finset.Ico_add_one_add_one_eq_Ioc,
      ← Finset.sum_Ico_add' (fun p : ℕ => 1 / (p : ℝ)^2)]
  simpa only [Nat.cast_add, Nat.cast_one, div_pow, one_pow, pow_one,
      show 2 - 1 = (1 : ℕ) by decide] using
    GeometricSieve.inversePowerTail m hP (le_refl 2)

lemma short_discrepancy {d N : ℕ} (P : ℕ) (hd : 0 < d) (hN : 0 < N) :
    ∑ p ∈ short P d N, (p : ℝ)^2 / (N : ℝ)^(1/24 : ℝ) ≤
      (N : ℝ)^(3/(d : ℝ) - 1/24) := by
  let m := Nat.nthRoot d N
  have hm : m^d ≤ N := Nat.pow_nthRoot_le (Or.inl hd.ne')
  have hc : (short P d N).card ≤ m := by
    apply le_trans (Finset.card_filter_le _ _)
    rw [Nat.card_Ioc]
    omega
  have hroot : (m : ℝ)^3 ≤ (N : ℝ)^(3/(d : ℝ)) := by
    calc
      _ = ((m : ℝ)^d)^(3 / (d : ℝ)) := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
        norm_cast
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by positivity)
  rw [Real.rpow_sub (by positivity), ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ hroot
  calc
    _ ≤ ∑ _p ∈ short P d N, (m : ℝ)^2 :=
      Finset.sum_le_sum (fun p hp => pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) 2)
    _ ≤ (m : ℝ)^3 := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ (m : ℝ) 2, mul_comm ((m : ℝ)^2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem cost_sum {P d N : ℕ} (hP : 0 < P) (hd : 0 < d) (hN : 0 < N) :
    ∑ p ∈ short P d N, costBound N p ≤
      1 / (P : ℝ) + (N : ℝ)^(3/(d : ℝ) - 1/24) := by
  unfold costBound
  rw [Finset.sum_add_distrib]
  exact add_le_add (inverse_short d N hP) (short_discrepancy P hd hN)

theorem discrepancy_limit {d : ℕ} (hd : 72 < d) :
    Tendsto (fun N : ℕ => (N : ℝ)^(3/(d : ℝ) - 1/24)) atTop (𝓝 0) := by
  have h : (0 : ℝ) < 1/24 - 3/(d : ℝ) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (72 : ℝ) < d by exact_mod_cast hd]
  simpa only [Function.comp_def, neg_sub] using
    (tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop

section Residues

variable {O C : Type}

def remainderMean (base : ℕ → Finset Label) (d : ℕ)
    (W : ℕ → ℕ → Label → Window O C) (u : ℕ → ℕ → Label → O → ℝ)
    (q N : ℕ) : ℝ :=
  avg (base N) fun x => ∑ o ∈ (W q N x).raw, (W q N x).residueRemainder d N (u q N x) o

def residueMean (base : ℕ → Finset Label) (W : ℕ → ℕ → Label → Window O C)
    (u : ℕ → ℕ → Label → O → ℝ) (q N p : ℕ) : ℝ :=
  avg (base N) fun x => ∑ o ∈ (W q N x).raw, (W q N x).residueCost p x (u q N x) o

lemma badMean_union (base : ℕ → Finset Label) {d : ℕ} (P : ℕ → ℕ)
    (W : ℕ → ℕ → Label → Window O C) (u : ℕ → ℕ → Label → O → ℝ)
    (q N : ℕ) (hd : 0 < d)
    (hu : ∀ x ∈ base N, ∀ o ∈ (W q N x).raw, 0 ≤ u q N x o ∧ u q N x o ≤ 1) :
    badMean base d P W q N ≤ remainderMean base d W u q N +
      ∑ p ∈ short (P q) d N, residueMean base W u q N p := by
  unfold badMean remainderMean residueMean avg
  rw [← Finset.sum_div, ← add_div, Finset.sum_comm (s := short (P q) d N),
      ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x hx => (W q N x).residue_union x hd (u q N x) (hu x hx))
    (by positivity)

/-- The cusp is discarded once for the union, allowing fractional main-body
    weights from averaging representatives. There is no uniformity in q. -/
def ResidueInputs (base : ℕ → Finset Label) (d : ℕ) (P : ℕ → ℕ)
    (W : ℕ → ℕ → Label → Window O C) : Prop :=
  ∃ (K : ℝ) (u : ℕ → ℕ → Label → O → ℝ), 0 ≤ K ∧ ∀ q,
    0 < P q ∧ Tendsto (remainderMean base d W u q) atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, (∀ x ∈ base N, ∀ o ∈ (W q N x).raw, 0 ≤ u q N x o ∧ u q N x o ≤ 1) ∧
      ∀ p : ℕ, p.Prime → P q < p → p^d ≤ N →
        residueMean base W u q N p ≤ K * costBound N p

theorem ResidueInputs.bad {base : ℕ → Finset Label} {d : ℕ} {P : ℕ → ℕ}
    {W : ℕ → ℕ → Label → Window O C} (hr : ResidueInputs base d P W) (hd : 72 < d) :
    ∃ K : ℝ, ∀ q, Upper (badMean base d P W q) (K / (P q : ℝ)) := by
  obtain ⟨K,u,hK,he⟩ := hr
  refine ⟨K, fun q b hb => ?_⟩
  obtain ⟨hP,hrem,hRes⟩ := he q
  have h := hrem.add (((discrepancy_limit hd).const_add (1 / (P q : ℝ))).const_mul K)
  rw [add_zero, mul_one_div, zero_add] at h
  filter_upwards [hRes, (tendsto_order.mp h).2 b hb, eventually_gt_atTop 0] with N hn hl hN
  have hpos : 0 < d := by omega
  refine lt_of_le_of_lt (le_trans (badMean_union base P W u q N hpos hn.1)
    (add_le_add_right ?_ _)) hl
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_sum hP hpos hN) hK)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp =>
    let hm := (mem_short hpos).mp hp
    hn.2 p hm.1 hm.2.1 hm.2.2

end Residues

#print axioms Window.label_bound
#print axioms FixedCounts.tendsto
#print axioms Body.finite_limit
#print axioms ResidueInputs.bad
#print axioms toMaskInputsOfWitness

end TwoMarked.Comparison
