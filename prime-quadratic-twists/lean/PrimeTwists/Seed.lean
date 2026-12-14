module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import PrimeTwists.Silverman
public import PrimeTwists.Pairing

@[expose] public section

/-!
# Squarefree twists in prescribed local classes

The argument is conditional on the split-discriminant consequence of
Bump–Friedberg–Hoffstein (Invent. Math. 102 (1990), pp. 543–544) for rational
elliptic curves and on the coprime root-number formula. The functions supplying
the conductor, sign and analytic continuation are parameters.

We construct the auxiliary prime by Dirichlet's theorem, apply the split input
once to the auxiliary twist, then multiply parameters. Only the first factor
is required to be in a specified arithmetic progression. The product is in
the specified *square classes*.
-/

namespace PrimeTwists
namespace Seed

open scoped ENat

/-- For every curve and every finite splitting set containing two and the conductor
primes, the BFH input supplies one positive split fundamental discriminant. The
target order is specified by the sign of the curve *before* twisting. -/
def BFHSplitInput (N : ShortCurve → ℕ) (w : ShortCurve → ℤˣ) (L : ShortCurve → ℂ → ℂ) : Prop :=
  ∀ (F : ShortCurve) (T : Finset ℕ), 2 ∈ T → (N F).primeFactors ⊆ T →
    ∃ (b : ℕ) (hb : (b : ℚ) ≠ 0), 1 < b ∧ Squarefree b ∧ localClass T 1 b ∧
      AnalyticAt ℂ (L (F.twist b hb)) 1 ∧
      analyticOrderAt (L (F.twist b hb)) 1 = (minimumRank (w F : ℤ) : ℕ∞)

/-- Minimal analytic order for the actual signed twist. Holomorphy is explicit. -/
def MinimalTwist (w : ShortCurve → ℤˣ) (L : ShortCurve → ℂ → ℂ)
    (E : ShortCurve) (d : ℤ) : Prop :=
  ∃ hd : (d : ℚ) ≠ 0, AnalyticAt ℂ (L (E.twist d hd)) 1 ∧
    analyticOrderAt (L (E.twist d hd)) 1 = (minimumRank (w (E.twist d hd) : ℤ) : ℕ∞)

/-- Every prime in the finite exclusion set is avoided. -/
def Avoids (X : Finset ℕ) (d : ℤ) : Prop :=
  ∀ p ∈ X, p.Prime → ¬ p ∣ d.natAbs

theorem Avoids.coprime {d : ℤ} {M : ℕ} (h : Avoids M.primeFactors d) (hM : M ≠ 0) :
    d.natAbs.Coprime M :=
  (Nat.coprime_of_dvd fun p hp hd => h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hM⟩) hp).symm

/-- Splitting rules out divisibility, including at 2. -/
theorem split_not_dvd {T : Finset ℕ} {b q : ℕ} (h : localClass T 1 b)
    (hq : q ∈ T) (hp : q.Prime) : ¬ q ∣ b := by
  let _ : Fact q.Prime := ⟨hp⟩
  intro hd
  have hz : legendreSym q b = 0 := (legendreSym.eq_zero_iff q _).mpr (by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd)
  rw [h.2 q hq hp, legendreSym.at_one] at hz
  exact one_ne_zero hz

theorem congruent_class {M : ℕ} {a t : ℤ} (h8 : 8 ∣ M) (ht : t ≡ a [ZMOD M]) :
    localClass M.primeFactors a t := by
  refine ⟨ht.of_dvd (by exact_mod_cast h8), ?_⟩
  intro p hp hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  have he := ht.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp))
  rw [legendreSym.mod p t, he.eq, ← legendreSym.mod p a]

theorem multiply_split {S T : Finset ℕ} {a t b : ℤ} (ht : localClass S a t)
    (hb : localClass T 1 b) (hST : S ⊆ T) : localClass S a (t * b) := by
  refine ⟨by simpa using ht.1.mul hb.1, ?_⟩
  intro p hp hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  rw [legendreSym.mul, ht.2 p hp hprime, hb.2 p (hST hp) hprime,
    legendreSym.at_one, mul_one]

/-- A signed prime parameter in the desired progression. The bound is on its
absolute value, so the statement includes negative discriminants. -/
theorem signed_prime {M : ℕ} {a : ℤ} (hM : M ≠ 0) (ha : IsCoprime a (M : ℤ))
    (σ : ℤˣ) (B : ℕ) :
    ∃ t : ℤ, B < t.natAbs ∧ t.natAbs.Prime ∧ t.sign = (σ : ℤ) ∧ t ≡ a [ZMOD M] := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · obtain ⟨p, hl, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hM ha
    exact ⟨p, hl, hp, Int.sign_natCast_of_ne_zero hp.ne_zero, he⟩
  · obtain ⟨p, hl, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hM ha.neg_left
    exact ⟨-(p : ℤ), by simpa, by simpa,
      by simp [Int.sign_neg, Int.sign_natCast_of_ne_zero hp.ne_zero],
      by simpa only [neg_neg] using he.neg⟩

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ} {L : ShortCurve → ℂ → ℂ}

/-- From one split discriminant for an auxiliary prime twist, produce arbitrarily
large signed squarefree twists in the given unit classes. -/
theorem signed_seed (hN : ∀ F, N F ≠ 0) (rule : ∀ F, RootTwistRule F (N F) w)
    (split : BFHSplitInput N w L) (E : ShortCurve) {M : ℕ} {a : ℤ}
    (hM : M ≠ 0) (h8 : 8 ∣ M) (ha : IsCoprime a (M : ℤ))
    (σ : ℤˣ) (X : Finset ℕ) (B : ℕ) :
    ∃ d : ℤ, B < d.natAbs ∧ Squarefree d ∧ d.sign = (σ : ℤ) ∧
      d.natAbs.Coprime M ∧ Avoids X d ∧ localClass M.primeFactors a d ∧
      MinimalTwist w L E d := by
  let U := M.primeFactors ∪ X
  obtain ⟨t, hlarge, hp, hsign, hres⟩ := signed_prime hM ha σ (max B (U.sup id))
  have ht : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hp.ne_zero)
  let F := E.twist t ht
  let T := insert 2 (insert t.natAbs (U ∪ (N F).primeFactors))
  have hUT : U ⊆ T := by intro r hr; simp [T, hr]
  have hNT : (N F).primeFactors ⊆ T := by intro r hr; simp [T, hr]
  obtain ⟨b, hb, hbig, hsq, hsplit, han, hord⟩ := split F T (by simp [T]) hNT
  have hc : t.natAbs.Coprime b :=
    hp.coprime_iff_not_dvd.mpr (split_not_dvd hsplit (by simp [T]) hp)
  have habs : (t * b).natAbs = t.natAbs * b := by simp [Int.natAbs_mul]
  have havoid : Avoids U (t * b) := by
    intro r hr hprime hdiv
    rw [habs] at hdiv
    rcases hprime.dvd_mul.mp hdiv with hdiv | hdiv
    · have hrle : r ≤ U.sup id := Finset.le_sup (f := id) hr
      have heq := (Nat.prime_dvd_prime_iff_eq hprime hp).mp hdiv
      omega
    · exact split_not_dvd hsplit (hUT hr) hprime hdiv
  have hm : Avoids M.primeFactors (t * b) :=
    fun r hr => havoid r (Finset.mem_union_left _ hr)
  refine ⟨t * b, ?_, ?_, ?_, hm.coprime hM,
    fun r hr => havoid r (Finset.mem_union_right _ hr),
    multiply_split (congruent_class h8 hres) hsplit
      (fun _ hr => hUT (Finset.mem_union_left _ hr)), ?_⟩
  · rw [habs]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hlarge)
      (Nat.le_mul_of_pos_right _ (by omega))
  · rw [← Int.squarefree_natAbs, habs]
    exact (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hsq⟩
  · rw [Int.sign_mul, hsign, Int.sign_natCast_of_ne_zero (by omega : b ≠ 0), mul_one]
  · let _ : NeZero (N F) := ⟨hN F⟩
    have hb' : ((b : ℤ) : ℚ) ≠ 0 := by simpa only [Int.cast_natCast] using hb
    have hsq' : Squarefree (b : ℤ) := Int.squarefree_natAbs.mp hsq
    have hw : (w (F.twist b hb) : ℤ) = (w F : ℤ) := by
      simpa only [Int.cast_natCast, Int.sign_natCast_of_ne_zero (by omega : b ≠ 0),
        mul_one] using (rule F).on_squares hNT b hb' hsq' hsplit
    rw [← hw] at hord
    have hd : ((t * b : ℤ) : ℚ) ≠ 0 := by
      rw [Int.cast_mul, Int.cast_natCast]
      exact mul_ne_zero ht hb
    refine ⟨hd, ?_⟩
    simpa only [F, ShortCurve.twist_twist, Int.cast_mul, Int.cast_natCast] using And.intro han hord

/-! ## Independent local choices -/

/-- The unit representatives may be chosen separately at every prime, using
one odd representative modulo eight at two. -/
def Prescribed (S : Finset ℕ) (u : ℕ → ℕ) (d : ℤ) : Prop :=
  d ≡ u 2 [ZMOD 8] ∧ ∀ p ∈ S, ∀ hp : p.Prime,
    @legendreSym p ⟨hp⟩ d = @legendreSym p ⟨hp⟩ (u p)

private def exponent (p : ℕ) : ℕ := if p = 2 then 3 else 1
private def modulus (p : ℕ) : ℕ := p ^ exponent p

private theorem prime_dvd_modulus (p : ℕ) : p ∣ modulus p := by
  exact dvd_pow_self _ (by unfold exponent; split <;> decide)

/-- CRT combines the local unit representatives into a reduced residue class.
The modulus retains the full test modulo eight. -/
theorem combined_class (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p) :
    ∃ M a : ℕ, M ≠ 0 ∧ 8 ∣ M ∧ S ⊆ M.primeFactors ∧ a.Coprime M ∧
      Prescribed S u a := by
  let M := ∏ p ∈ S, modulus p
  have hne : ∀ p ∈ S, modulus p ≠ 0 := fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hroot : ∀ p ∈ S, modulus p ∣ M := fun _ hp => Finset.dvd_prod_of_mem modulus hp
  have hpw : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime modulus) := by
    intro p hp q hq hpq
    exact (((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq).pow_left _).pow_right _
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset u modulus S hne hpw
  refine ⟨M, a, hM, by simpa [modulus, exponent] using hroot 2 h2, ?_, ?_, ?_⟩
  · intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨hS p hp, (prime_dvd_modulus p).trans (hroot p hp), hM⟩
  · refine Nat.coprime_prod_right_iff.mpr ?_
    intro p hp
    exact (ha p hp).gcd_eq.trans ((hu p hp).pow_right (exponent p))
  · refine ⟨?_, ?_⟩
    · have h : a ≡ u 2 [MOD 8] := by simpa [modulus, exponent] using ha 2 h2
      exact_mod_cast h
    · intro p hp hprime
      let _ : Fact p.Prime := ⟨hprime⟩
      have he := Int.natCast_modEq_iff.mpr ((ha p hp).of_dvd (prime_dvd_modulus p))
      rw [legendreSym.mod p a, he.eq, ← legendreSym.mod p (u p)]

/-- Lemma 2.1 for a finite list of prime-by-prime prescriptions and any bound. -/
theorem prescribed_seed (hN : ∀ F, N F ≠ 0) (rule : ∀ F, RootTwistRule F (N F) w)
    (split : BFHSplitInput N w L) (E : ShortCurve)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p)
    (σ : ℤˣ) (X : Finset ℕ) (B : ℕ) :
    ∃ d : ℤ, B < d.natAbs ∧ Squarefree d ∧ d.sign = (σ : ℤ) ∧
      Avoids (S ∪ X) d ∧ Prescribed S u d ∧ MinimalTwist w L E d := by
  obtain ⟨M, a, hM, h8, hsub, ha, hpres⟩ := combined_class S h2 hS u hu
  obtain ⟨d, hb, hsq, hs, _, hav, hr, hmin⟩ :=
    signed_seed hN rule split E hM h8 ha.isCoprime σ (S ∪ X) B
  exact ⟨d, hb, hsq, hs, hav, ⟨hr.1.trans hpres.1, fun p hp hprime =>
    (hr.2 p (hsub hp) hprime).trans (hpres.2 p hp hprime)⟩, hmin⟩

theorem infinite_prescribed_seeds (hN : ∀ F, N F ≠ 0)
    (rule : ∀ F, RootTwistRule F (N F) w) (split : BFHSplitInput N w L) (E : ShortCurve)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p) (σ : ℤˣ) (X : Finset ℕ) :
    Set.Infinite {d : ℤ | Squarefree d ∧ d.sign = (σ : ℤ) ∧
      Avoids (S ∪ X) d ∧ Prescribed S u d ∧ MinimalTwist w L E d} := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image Int.natAbs).bddAbove
  obtain ⟨d, hbig, hd⟩ := prescribed_seed hN rule split E S h2 hS u hu σ X B
  exact (not_lt_of_ge (hB ⟨d, hd, rfl⟩)) hbig

/-! ## Odd discriminants and the complementary twist -/

/-- For odd fundamental discriminants 1 or 5 modulo 8, the Kronecker value at
two is respectively +1 or -1. Mathlib's Jacobi symbol at two is 1 for both,
so the dyadic factor appears separately here. -/
def dyadic (d : ℤ) : ℤ := if d ≡ 1 [ZMOD 8] then 1 else -1

/-- Coprime twist formula for all odd fundamental discriminants, allowing 1. -/
def OddRootTwistRule (E : ShortCurve) (n : ℕ) (w : ShortCurve → ℤˣ) : Prop :=
  ∀ (d : ℤ) (hd : (d : ℚ) ≠ 0), Squarefree d → d ≡ 1 [ZMOD 4] → d.gcd n = 1 →
    (w (E.twist d hd) : ℤ) =
      (w E : ℤ) * d.sign * dyadic d ^ n.factorization 2 * jacobiSym d n

theorem OddRootTwistRule.restrict {E : ShortCurve} {n : ℕ} (h : OddRootTwistRule E n w) :
    RootTwistRule E n w := by
  intro d hd hsq h8 hc
  simpa [dyadic, h8] using h d hd hsq (h8.of_dvd (by decide : (4 : ℤ) ∣ 8)) hc

theorem jacobi_congr {S : Finset ℕ} {n : ℕ} {d D : ℤ}
    (h : localClass S d D) (hs : n.primeFactors ⊆ S) : jacobiSym D n = jacobiSym d n := by
  unfold jacobiSym
  rw [List.pmap_eq_map_attach, List.pmap_eq_map_attach]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  exact h.2 p (hs (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr p.property))
    (Nat.prime_of_mem_primeFactorsList p.property)

private theorem sign_sq {d : ℤ} (hd : d ≠ 0) : d.sign ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hd with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    norm_num
  · rw [Int.sign_eq_one_of_pos h, one_pow]

/-- Only the two signs at infinity remain in the comparison. -/
theorem compare_signs {n : ℕ} {E : ShortCurve} (rule : OddRootTwistRule E n w)
    {S : Finset ℕ} (hs : n.primeFactors ⊆ S) {d D : ℤ}
    (hd : (d : ℚ) ≠ 0) (hD : (D : ℚ) ≠ 0)
    (hsqd : Squarefree d) (hsqD : Squarefree D) (h4 : d ≡ 1 [ZMOD 4])
    (hcd : d.natAbs.Coprime n) (hcD : D.natAbs.Coprime n) (h : localClass S d D) :
    (w (E.twist D hD) : ℤ) = D.sign * d.sign * (w (E.twist d hd) : ℤ) := by
  have h4' := (h.1.of_dvd (by decide : (4 : ℤ) ∣ 8)).trans h4
  have he : dyadic D = dyadic d := by
    have hiff : D ≡ 1 [ZMOD 8] ↔ d ≡ 1 [ZMOD 8] :=
      ⟨fun h' => h.1.symm.trans h', fun h' => h.1.trans h'⟩
    simp only [dyadic, hiff]
  rw [rule D hD hsqD h4' hcD, rule d hd hsqd h4 hcd, he, jacobi_congr h hs]
  linear_combination
    -(D.sign * (w E : ℤ) * dyadic d ^ n.factorization 2 * jacobiSym d n) * sign_sq hsqd.ne_zero

/-- The product of two matching odd discriminants is locally square. -/
theorem product_split {M : ℕ} {d D : ℤ} (hc : d.natAbs.Coprime M)
    (h4 : d ≡ 1 [ZMOD 4]) (h : localClass M.primeFactors d D) :
    localClass M.primeFactors 1 (D * d) := by
  constructor
  · refine (h.1.mul_right d).trans ?_
    obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp h4.symm
    rw [hk]
    apply Int.ModEq.symm
    exact Int.modEq_iff_add_fac.mpr ⟨k + 2 * k ^ 2, by ring⟩
  · intro p hp hprime
    let _ : Fact p.Prime := ⟨hprime⟩
    have hnd : ¬p ∣ d.natAbs :=
      hprime.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    have hd : (d : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    rw [legendreSym.mul, h.2 p hp hprime, ← sq, legendreSym.sq_one p hd, legendreSym.at_one]

private theorem coprime_of_support {M n a : ℕ} (hn : n ≠ 0)
    (h : n.primeFactors ⊆ M.primeFactors) (hc : a.Coprime M) : a.Coprime n := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpn
  have hd := Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩))
  exact hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hd)

/-- Constancy for a signed squarefree family, including parameters which are 3
modulo 4. The support hypotheses allow arbitrary powers of bad primes. -/
theorem sign_constant (hN : ∀ F, N F ≠ 0) (rule : ∀ F, OddRootTwistRule F (N F) w)
    (E : ShortCurve) {S : Finset ℕ} (h2 : 2 ∈ S) (hs : (N E).primeFactors ⊆ S)
    (hn : (N E.negTwist).primeFactors ⊆ S) {d D : ℤ}
    (hd : (d : ℚ) ≠ 0) (hD : (D : ℚ) ≠ 0) (hsqd : Squarefree d) (hsqD : Squarefree D)
    (havd : Avoids S d) (havD : Avoids S D) (h : localClass S d D) (he : D.sign = d.sign) :
    w (E.twist D hD) = w (E.twist d hd) := by
  apply Units.ext
  by_cases h4 : d ≡ 1 [ZMOD 4]
  · have hac : Avoids (N E).primeFactors d := fun p hp => havd p (hs hp)
    have hAc : Avoids (N E).primeFactors D := fun p hp => havD p (hs hp)
    rw [compare_signs (rule E) hs hd hD hsqd hsqD h4 (hac.coprime (hN E))
      (hAc.coprime (hN E)) h, he, ← sq, sign_sq hsqd.ne_zero, one_mul]
  · have h4' : -d ≡ 1 [ZMOD 4] := by
      have hodd : ¬ (2 : ℤ) ∣ d := fun hdiv =>
        havd 2 h2 Nat.prime_two (Int.natCast_dvd.mp hdiv)
      unfold Int.ModEq at *
      omega
    have hac : Avoids (N E.negTwist).primeFactors (-d) := by
      intro p hp hprime
      rw [Int.natAbs_neg]
      exact havd p (hn hp) hprime
    have hAc : Avoids (N E.negTwist).primeFactors (-D) := by
      intro p hp hprime
      rw [Int.natAbs_neg]
      exact havD p (hn hp) hprime
    have hneg : localClass S (-d) (-D) := by
      refine ⟨h.1.neg, ?_⟩
      intro p hp hprime
      let _ : Fact p.Prime := ⟨hprime⟩
      rw [← neg_one_mul D, ← neg_one_mul d, legendreSym.mul, legendreSym.mul, h.2 p hp hprime]
    have hm := compare_signs (rule E.negTwist) hn
      (by simpa only [Int.cast_neg, neg_ne_zero] using hd : ((-d : ℤ) : ℚ) ≠ 0)
      (by simpa only [Int.cast_neg, neg_ne_zero] using hD : ((-D : ℤ) : ℚ) ≠ 0)
      (by simpa only [← Int.squarefree_natAbs, Int.natAbs_neg] using hsqd)
      (by simpa only [← Int.squarefree_natAbs, Int.natAbs_neg] using hsqD)
      h4' (hac.coprime (hN _)) (hAc.coprime (hN _)) hneg
    rw [Int.sign_neg, Int.sign_neg, he, neg_mul_neg, ← sq, sign_sq hsqd.ne_zero, one_mul] at hm
    simpa only [ShortCurve.negTwist, ShortCurve.twist_twist, Int.cast_neg, neg_mul_neg,
      one_mul] using hm

/-- A second application supplies a coprime discriminant with the opposite root
number. It can avoid further primes and yields a split imaginary discriminant. -/
theorem complementary_seed (hN : ∀ F, N F ≠ 0) (rule : ∀ F, OddRootTwistRule F (N F) w)
    (split : BFHSplitInput N w L) (E : ShortCurve) {M : ℕ}
    (hM : M ≠ 0) (h8 : 8 ∣ M) (hNM : (N E).primeFactors ⊆ M.primeFactors) {d : ℤ} (hd : (d : ℚ) ≠ 0)
    (hsqd : Squarefree d) (h4 : d ≡ 1 [ZMOD 4]) (hcd : d.natAbs.Coprime M) (X : Finset ℕ) :
    ∃ (D : ℤ) (hD : (D : ℚ) ≠ 0), 4 < D.natAbs ∧ Squarefree D ∧ D ≡ 1 [ZMOD 4] ∧
      D.natAbs.Coprime M ∧ Avoids X D ∧ D.natAbs.Coprime d.natAbs ∧ D.sign = -d.sign ∧
      localClass M.primeFactors d D ∧ D * d < -4 ∧ Squarefree (D * d) ∧
      localClass M.primeFactors 1 (D * d) ∧
      (w (E.twist D hD) : ℤ) = -(w (E.twist d hd) : ℤ) ∧ MinimalTwist w L E D := by
  have hu : IsCoprime d (M : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcd
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (σ : ℤ) = -d.sign := by
    rcases lt_or_gt_of_ne hsqd.ne_zero with h | h
    · exact ⟨1, by simp [Int.sign_eq_neg_one_of_neg h]⟩
    · exact ⟨-1, by simp [Int.sign_eq_one_of_pos h]⟩
  obtain ⟨D, hbig, hsqD, hs, hcD, havoid, hloc, hmin⟩ :=
    signed_seed hN (fun F => (rule F).restrict) split E hM h8 hu σ
      (d.natAbs.primeFactors ∪ X) 4
  have hD : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsqD.ne_zero
  have hx : Avoids X D := fun p hp => havoid p (Finset.mem_union_right _ hp)
  have ha : Avoids d.natAbs.primeFactors D := fun p hp => havoid p (Finset.mem_union_left _ hp)
  have hc := ha.coprime (Int.natAbs_ne_zero.mpr hsqd.ne_zero)
  have hsign : D.sign * d.sign = -1 := by
    rw [hs, hσ, neg_mul, ← sq, sign_sq hsqd.ne_zero]
  refine ⟨D, hD, hbig, hsqD, (hloc.1.of_dvd (by decide : (4 : ℤ) ∣ 8)).trans h4,
    hcD, hx, hc, hs.trans hσ, hloc, ?_, ?_, product_split hcd h4 hloc, ?_, hmin⟩
  · have hneg := Int.sign_eq_neg_one_iff_neg.mp ((Int.sign_mul D d).trans hsign)
    have hlarge : 4 < (D * d).natAbs := by
      rw [Int.natAbs_mul]
      exact hbig.trans_le (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hsqd.ne_zero))
    omega
  · rw [← Int.squarefree_natAbs, Int.natAbs_mul]
    exact (Nat.squarefree_mul hc).mpr
      ⟨Int.squarefree_natAbs.mpr hsqD, Int.squarefree_natAbs.mpr hsqd⟩
  · rw [compare_signs (rule E) hNM hd hD hsqd hsqD h4
      (coprime_of_support (hN E) hNM hcd) (coprime_of_support (hN E) hNM hcD) hloc,
      hsign, neg_one_mul]

/-- The two applications and the paired derivative for the actual continuations.
The modulus need contain only the primes of the conductor. -/
theorem paired_seed (hL : ∀ F, Continues F (L F))
    (hFE : ∀ F, FunctionalEquation (L F) (N F) (w F))
    (rule : ∀ F, OddRootTwistRule F (N F) w) (split : BFHSplitInput N w L)
    (E : ShortCurve) {M : ℕ} (hM : M ≠ 0) (h8 : 8 ∣ M)
    (hNM : (N E).primeFactors ⊆ M.primeFactors)
    {a : ℤ} (ha : IsCoprime a (M : ℤ)) (ha4 : a ≡ 1 [ZMOD 4])
    (σ : ℤˣ) (X : Finset ℕ) (B : ℕ) :
    ∃ (d D : ℤ) (hd : (d : ℚ) ≠ 0) (hD : (D : ℚ) ≠ 0),
      B < d.natAbs ∧ 4 < D.natAbs ∧ Squarefree d ∧ Squarefree D ∧
      d ≡ 1 [ZMOD 4] ∧ D ≡ 1 [ZMOD 4] ∧ d.sign = (σ : ℤ) ∧ D.sign = -(σ : ℤ) ∧
      d.natAbs.Coprime M ∧ D.natAbs.Coprime M ∧ D.natAbs.Coprime d.natAbs ∧
      Avoids X d ∧ Avoids X D ∧ localClass M.primeFactors a d ∧
      localClass M.primeFactors d D ∧ D * d < -4 ∧ Squarefree (D * d) ∧
      localClass M.primeFactors 1 (D * d) ∧
      (w (E.twist D hD) : ℤ) = -(w (E.twist d hd) : ℤ) ∧
      MinimalTwist w L E d ∧ MinimalTwist w L E D ∧
      deriv (fun s => L (E.twist D hD) s * L (E.twist d hd) s) 1 ≠ 0 := by
  have hN : ∀ F, N F ≠ 0 := fun F => (hFE F).1.ne'
  obtain ⟨d, hl, hsqd, hs, hcd, hx, hloc, hmin⟩ :=
    signed_seed hN (fun F => (rule F).restrict) split E hM h8 ha σ X B
  have hd : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsqd.ne_zero
  have hd4 := (hloc.1.of_dvd (by decide : (4 : ℤ) ∣ 8)).trans ha4
  obtain ⟨D, hD, hbig, hsqD, hD4, hcD, hX, hc, hsD, hlocD, hneg, hsq, hsplit, hw, hminD⟩ :=
    complementary_seed hN rule split E hM h8 hNM hd hsqd hd4 hcd X
  refine ⟨d, D, hd, hD, hl, hbig, hsqd, hsqD, hd4, hD4, hs, hsD.trans (congrArg Neg.neg hs),
    hcd, hcD, hc, hx, hX, hloc, hlocD, hneg, hsq, hsplit, hw, hmin, hminD, ?_⟩
  obtain ⟨_, _, hdmin⟩ := hmin
  obtain ⟨_, _, hDmin⟩ := hminD
  rw [hw] at hDmin
  exact ((hL (E.twist d hd)).paired_derivative (hL (E.twist D hD))
    (hFE (E.twist d hd)) hDmin).mpr hdmin

#print axioms signed_seed
#print axioms combined_class
#print axioms prescribed_seed
#print axioms infinite_prescribed_seeds
#print axioms compare_signs
#print axioms sign_constant
#print axioms product_split
#print axioms complementary_seed
#print axioms paired_seed

end Seed
end PrimeTwists
