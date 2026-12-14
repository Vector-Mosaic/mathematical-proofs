module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

/-!
# Quadratic signatures of local units

A signature is the image of a residue unit modulo squares. The neutral value
assigned to nonunits only makes the function total. Multiplicativity and the
local tests below impose the relevant coprimality hypotheses explicitly.
-/

namespace PrimeTwists

/-- Subgroup of squares in the group of units modulo M. -/
def squareUnits (M : ℕ) : Subgroup (ZMod M)ˣ :=
  (powMonoidHom 2 : (ZMod M)ˣ →* (ZMod M)ˣ).range

/-- Unit square classes, with multiplication induced by multiplication of units. -/
abbrev UnitSignatures (M : ℕ) := (ZMod M)ˣ ⧸ squareUnits M

/-- Signature on the positive integers prime to M, extended by one elsewhere. -/
def residueSig (M n : ℕ) : UnitSignatures M :=
  if h : n.Coprime M then QuotientGroup.mk' (squareUnits M) (ZMod.unitOfCoprime n h) else 1

theorem unitSignatures_finite (M : ℕ) [NeZero M] : Finite (UnitSignatures M) := by
  infer_instance

theorem residueSig_inv {M : ℕ} (s : UnitSignatures M) : s⁻¹ = s := by
  refine QuotientGroup.induction_on s ?_
  intro u
  apply inv_eq_of_mul_eq_one_right
  change ((u * u : (ZMod M)ˣ) : UnitSignatures M) = 1
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, pow_two u⟩

theorem residueSig_one (M : ℕ) : residueSig M 1 = 1 := by
  rw [residueSig, dite_eq_left (Nat.coprime_one_left M)]
  have hu : ZMod.unitOfCoprime 1 (Nat.coprime_one_left M) = 1 := by
    apply Units.ext
    simp
  rw [hu, map_one]

theorem residueSig_mul {M p n : ℕ} (h : Nat.Coprime (p * n) M) :
    residueSig M (p * n) = residueSig M p * residueSig M n := by
  obtain ⟨hp, hn⟩ := Nat.coprime_mul_iff_left.mp h
  rw [residueSig, dite_eq_left h, residueSig, dite_eq_left hp, residueSig, dite_eq_left hn, ← map_mul]
  apply congrArg (QuotientGroup.mk' (squareUnits M))
  apply Units.ext
  simp

theorem residueSig_mod (M n : ℕ) : residueSig M (n % M) = residueSig M n := by
  have h : (n % M).Coprime M ↔ n.Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime]
  by_cases hn : n.Coprime M
  · rw [residueSig, dite_eq_left (h.mpr hn), residueSig, dite_eq_left hn]
    apply congrArg (QuotientGroup.mk' (squareUnits M))
    apply Units.ext
    simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_mod]
  · rw [residueSig, dite_eq_right (mt h.mp hn), residueSig, dite_eq_right hn]

theorem residueSig_congr {M a b : ℕ} (h : a ≡ b [MOD M]) :
    residueSig M a = residueSig M b := by
  rw [← residueSig_mod M a, ← residueSig_mod M b, show a % M = b % M from h]

theorem residueSig_eq_iff {M a b : ℕ} (ha : a.Coprime M) (hb : b.Coprime M) :
    residueSig M a = residueSig M b ↔
      ∃ u : (ZMod M)ˣ, (a : ZMod M) = (b : ZMod M) * (u : ZMod M) ^ 2 := by
  rw [residueSig, dite_eq_left ha, residueSig, dite_eq_left hb, eq_comm, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, he⟩
    refine ⟨u, ?_⟩
    simpa only [powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime] using congrArg Units.val he.symm
  · rintro ⟨u, he⟩
    refine ⟨u ^ 2, ⟨u, rfl⟩, Units.ext ?_⟩
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using he.symm

/-- The square multiplier may be taken to be a natural number prime to M. -/
theorem residueSig_eq_iff_nat {M a b : ℕ} [NeZero M] (ha : a.Coprime M) (hb : b.Coprime M) :
    residueSig M a = residueSig M b ↔ ∃ u : ℕ, u.Coprime M ∧ a ≡ b * u ^ 2 [MOD M] := by
  rw [residueSig_eq_iff ha hb]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.val.val, ZMod.val_coe_unit_coprime u, ?_⟩
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  · rintro ⟨u, hcop, hu⟩
    refine ⟨ZMod.unitOfCoprime u hcop, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow] at hu
    exact hu

theorem residueSig_surjective (M : ℕ) [NeZero M] (s : UnitSignatures M) :
    ∃ n : ℕ, n.Coprime M ∧ residueSig M n = s := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (squareUnits M) s
  refine ⟨u.val.val, ZMod.val_coe_unit_coprime u, ?_⟩
  rw [residueSig, dite_eq_left (ZMod.val_coe_unit_coprime u)]
  apply congrArg (QuotientGroup.mk' (squareUnits M))
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- Every abstract local signature occurs at arbitrarily large primes. This
only imposes the residue conditions. -/
theorem exists_prime_with_signature {M : ℕ} [NeZero M] (s : UnitSignatures M) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p.Coprime M ∧ residueSig M p = s := by
  obtain ⟨n, hn, hsig⟩ := residueSig_surjective M s
  obtain ⟨p, hpB, hp, he⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime _ _).mpr hn) B
  have hcop : p.Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, he, ZMod.isUnit_iff_coprime]
    exact hn
  exact ⟨p, hpB, hp, hcop, (residueSig_congr (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp he)).trans hsig⟩

theorem residueSig_eq_one_iff {M a : ℕ} (ha : a.Coprime M) :
    residueSig M a = 1 ↔ IsSquare (a : ZMod M) := by
  rw [← residueSig_one M, residueSig_eq_iff ha (Nat.coprime_one_left M)]
  simp only [Nat.cast_one, one_mul, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    have h : IsUnit (u ^ 2) := hu ▸ (ZMod.isUnit_iff_coprime a M).mpr ha
    exact ⟨(isUnit_pow_iff two_ne_zero |>.mp h).unit, hu⟩

/-- In the elementary 2-group equality of the classes is equivalent to the
product lying in the square class of 1. -/
theorem residueSig_eq_iff_square_product {M a b : ℕ} (ha : a.Coprime M) (hb : b.Coprime M) :
    residueSig M a = residueSig M b ↔ IsSquare ((a * b : ℕ) : ZMod M) := by
  have hab := Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩
  rw [← residueSig_eq_one_iff hab, residueSig_mul hab, ← eq_inv_iff_mul_eq_one, residueSig_inv]

/-- CRT applies to the product square test, so no coherent choice of local
square roots is needed. -/
theorem residueSig_coprime_moduli {m n a b : ℕ} (h : m.Coprime n)
    (ha : a.Coprime (m * n)) (hb : b.Coprime (m * n)) :
    residueSig (m * n) a = residueSig (m * n) b ↔
      residueSig m a = residueSig m b ∧ residueSig n a = residueSig n b := by
  obtain ⟨ham, han⟩ := Nat.coprime_mul_iff_right.mp ha
  obtain ⟨hbm, hbn⟩ := Nat.coprime_mul_iff_right.mp hb
  rw [residueSig_eq_iff_square_product ha hb, residueSig_eq_iff_square_product ham hbm,
    residueSig_eq_iff_square_product han hbn]
  let e := ZMod.chineseRemainder h
  constructor
  · rintro ⟨u, hu⟩
    have hr := congrArg e hu
    rw [map_natCast, map_mul] at hr
    exact ⟨⟨(e u).1, congrArg Prod.fst hr⟩, ⟨(e u).2, congrArg Prod.snd hr⟩⟩
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨e.symm (v, w), e.injective ?_⟩
    rw [map_natCast, map_mul, e.apply_symm_apply]
    exact Prod.ext hv hw

private theorem unit_sq_eight (u : (ZMod 8)ˣ) : (u : ZMod 8) ^ 2 = 1 := by
  have h : ∀ x y : ZMod 8, x * y = 1 → x ^ 2 = 1 := by decide
  exact h u u.inv u.val_inv

theorem residueSig_eight {a b : ℕ} (ha : a.Coprime 8) (hb : b.Coprime 8) :
    residueSig 8 a = residueSig 8 b ↔ a % 8 = b % 8 := by
  rw [residueSig_eq_iff ha hb, ← ZMod.natCast_eq_natCast_iff']
  constructor
  · rintro ⟨u, hu⟩
    rwa [unit_sq_eight, mul_one] at hu
  · intro h
    exact ⟨1, by simpa using h⟩

theorem residueSig_prime {p a b : ℕ} [Fact p.Prime] (ha : a.Coprime p) (hb : b.Coprime p) :
    residueSig p a = residueSig p b ↔ legendreSym p a = legendreSym p b := by
  have hab : ((a * b : ℕ) : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)).ne_zero
  have hb' : ((b : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hb).ne_zero
  have hs : legendreSym p b * legendreSym p b = 1 := by
    rw [← pow_two]
    exact legendreSym.sq_one p hb'
  rw [residueSig_eq_iff_square_product ha hb, ← legendreSym.eq_one_iff' p hab,
    Nat.cast_mul, legendreSym.mul]
  constructor
  · intro h
    calc
      legendreSym p a = legendreSym p a * (legendreSym p b * legendreSym p b) := by rw [hs, mul_one]
      _ = legendreSym p b := by rw [← mul_assoc, h, one_mul]
  · intro h
    rwa [h]

private theorem residueSig_prime_product (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    {a b : ℕ} (ha : a.Coprime (∏ p ∈ S, p)) (hb : b.Coprime (∏ p ∈ S, p)) :
    residueSig (∏ p ∈ S, p) a = residueSig (∏ p ∈ S, p) b ↔
      ∀ p ∈ S, residueSig p a = residueSig p b := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true, iff_true]
    rw [← residueSig_mod 1 a, ← residueSig_mod 1 b, Nat.mod_one, Nat.mod_one]
  | @insert p S hnot ih =>
    have hps : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hpp := hp p (Finset.mem_insert_self p S)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.coprime_prod_right_iff.mpr ?_
      intro q hq
      exact (Nat.coprime_primes hpp (hps q hq)).mpr (fun h => hnot (h ▸ hq))
    rw [Finset.prod_insert hnot] at ha hb ⊢
    rw [residueSig_coprime_moduli hcop ha hb, Finset.forall_mem_insert,
      ih hps (Nat.coprime_mul_iff_right.mp ha).2 (Nat.coprime_mul_iff_right.mp hb).2]

/-- The canonical modulus has precisely the odd prime tests and the mod-8 test. -/
theorem residueSig_eq_iff_tests (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (ho : ∀ p ∈ S, p ≠ 2) {a b : ℕ}
    (ha : a.Coprime (8 * ∏ p ∈ S, p)) (hb : b.Coprime (8 * ∏ p ∈ S, p)) :
    residueSig (8 * ∏ p ∈ S, p) a = residueSig (8 * ∏ p ∈ S, p) b ↔
      a % 8 = b % 8 ∧ ∀ p, ∀ h : p ∈ S,
        @legendreSym p ⟨hp p h⟩ a = @legendreSym p ⟨hp p h⟩ b := by
  have hcop : Nat.Coprime 8 (∏ p ∈ S, p) := by
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro p h
    exact ((Nat.coprime_primes Nat.prime_two (hp p h)).mpr (ho p h).symm).pow_left 3
  obtain ⟨ha8, has⟩ := Nat.coprime_mul_iff_right.mp ha
  obtain ⟨hb8, hbs⟩ := Nat.coprime_mul_iff_right.mp hb
  rw [residueSig_coprime_moduli hcop ha hb, residueSig_eight ha8 hb8,
    residueSig_prime_product S hp has hbs]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun h => ?_
  have : Fact p.Prime := ⟨hp p h⟩
  exact residueSig_prime (Nat.coprime_prod_right_iff.mp has p h)
    (Nat.coprime_prod_right_iff.mp hbs p h)

/-- Given an odd squarefree seed m > 1, there are arbitrarily large odd
primes at which it is a nonsquare unit. Write m = p k, prescribe a nonsquare
at p and 1 modulo 4k, then apply Dirichlet and quadratic reciprocity. -/
theorem exists_fresh_nonresidue {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hs : Squarefree m) (B : ℕ) :
    ∃ r : ℕ, B < r ∧ r.Prime ∧ Odd r ∧ m.Coprime r ∧ ¬ IsSquare (m : ZMod r) := by
  obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hm.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hk : k ≠ 0 := right_ne_zero_of_mul (Nat.zero_lt_of_lt hm).ne'
  have : NeZero k := ⟨hk⟩
  have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat (dvd_mul_right p k)
  have hcop : p.Coprime (4 * k) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.odd_mul.mp ho).1.coprime_two_right.pow_right 2, Nat.coprime_of_squarefree_mul hs⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  let e := ZMod.chineseRemainder hcop
  have hpair : IsUnit ((u : ZMod p), (1 : ZMod (4 * k))) :=
    Prod.isUnit_iff.mpr ⟨u.isUnit, isUnit_one⟩
  obtain ⟨r, hrg, hr, hx⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (hpair.map e.symm) (max B (p * k))
  have : Fact r.Prime := ⟨hr⟩
  have he := congrArg e hx
  rw [map_natCast, e.apply_symm_apply] at he
  have hrp : (r : ZMod p) = u := congrArg Prod.fst he
  have hr4k : (r : ZMod (4 * k)) = 1 := congrArg Prod.snd he
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hr4k
  obtain ⟨hr4, hrk⟩ := Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.odd_mul.mp ho).2.coprime_two_left.pow_left 2) |>.mpr hr4k
  have h4 : r % 4 = 1 := hr4
  have hkg : jacobiSym (r : ℤ) k = 1 := by
    have hmod : (r : ℤ) % k = 1 % (k : ℤ) := by
      exact_mod_cast (show r % k = 1 % k from hrk)
    exact (jacobiSym.mod_left' hmod).trans (jacobiSym.one_left k)
  have hpg : legendreSym p r = -1 := by
    rw [legendreSym, Int.cast_natCast, hrp]
    exact hu
  obtain ⟨hB, hm'⟩ := max_lt_iff.mp hrg
  refine ⟨r, hB, hr, Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4),
    (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_of_lt hm) hm')).symm, ?_⟩
  rw [← legendreSym.eq_neg_one_iff' r, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' ho h4,
    jacobiSym.mul_right' _ hp.ne_zero hk, ← jacobiSym.legendreSym.to_jacobiSym, hpg, hkg, mul_one]

/-- The new prime enlarges the modulus, preserves every prior condition on the
seed's class, and excludes the neutral class and all perfect squares. -/
theorem extend_nontrivial_signature {M m : ℕ} [NeZero M] (ha : m.Coprime M)
    (hm : 1 < m) (ho : Odd m) (hs : Squarefree m) (B : ℕ) :
    ∃ r : ℕ, B < r ∧ r.Prime ∧ Odd r ∧ ¬ r ∣ M ∧ m.Coprime (M * r) ∧
      residueSig (M * r) m ≠ 1 ∧
      ∀ n : ℕ, n.Coprime (M * r) → residueSig (M * r) n = residueSig (M * r) m →
        residueSig M n = residueSig M m ∧ ¬ IsSquare n := by
  obtain ⟨r, hrg, hr, hodd, hmr, hns⟩ := exists_fresh_nonresidue hm ho hs (max B M)
  obtain ⟨hB, hM⟩ := max_lt_iff.mp hrg
  have hnd : ¬r ∣ M := Nat.not_dvd_of_pos_of_lt (NeZero.pos M) hM
  have hcop := (hr.coprime_iff_not_dvd.mpr hnd).symm
  have hnew := Nat.coprime_mul_iff_right.mpr ⟨ha, hmr⟩
  have hne : residueSig (M * r) m ≠ 1 := by
    intro heq
    rw [← residueSig_one (M * r)] at heq
    have hur := ((residueSig_coprime_moduli hcop hnew (Nat.coprime_one_left _)).mp heq).2
    rw [residueSig_one] at hur
    exact hns ((residueSig_eq_one_iff hmr).mp hur)
  refine ⟨r, hB, hr, hodd, hnd, hnew, hne, ?_⟩
  intro n hn heq
  refine ⟨((residueSig_coprime_moduli hcop hn hnew).mp heq).1, ?_⟩
  rintro ⟨x, rfl⟩
  apply hne
  rw [← heq, residueSig_eq_one_iff hn]
  exact ⟨x, Nat.cast_mul x x⟩

#print axioms unitSignatures_finite
#print axioms residueSig_inv
#print axioms residueSig_one
#print axioms residueSig_mul
#print axioms residueSig_mod
#print axioms residueSig_congr
#print axioms residueSig_eq_iff
#print axioms residueSig_eq_iff_nat
#print axioms residueSig_surjective
#print axioms exists_prime_with_signature
#print axioms residueSig_eq_one_iff
#print axioms residueSig_eq_iff_square_product
#print axioms residueSig_coprime_moduli
#print axioms residueSig_eight
#print axioms residueSig_prime
#print axioms residueSig_eq_iff_tests
#print axioms exists_fresh_nonresidue
#print axioms extend_nontrivial_signature

end PrimeTwists
