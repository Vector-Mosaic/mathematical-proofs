module

public import PrimeTwists.CMInput
public import PrimeTwists.LieCoordinate
public import PrimeTwists.OrderLatticeBasic

@[expose] public section

/-!
# Local equations across the whole norm window

All coordinates, including those at two, are needed on every retained
degree. Only the correspondence with maximal orders uses squarefreeness.
-/

noncomputable section
namespace PrimeTwists
open LatticeTheta
open scoped Classical

namespace Level
variable (n : ℕ)
abbrev Slot := Fin n.primeFactors.card
def primes : Slot n ≃ ↥n.primeFactors :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe n.primeFactors)).symm
abbrev q (i : Slot n) := (primes n i).val
theorem prime (i : Slot n) : (q n i).Prime :=
  (Nat.mem_primeFactors.mp (primes n i).property).1
theorem dvd (i : Slot n) : q n i ∣ n :=
  Nat.dvd_of_mem_primeFactors (primes n i).property

/-- Parameterize a nontrivial prime power as q^(e+1). -/
def e (i : Slot n) := n.factorization (q n i) - 1

theorem exponent (i : Slot n) : e n i + 1 = n.factorization (q n i) := by
  have h : 0 < n.factorization (q n i) := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact (primes n i).property))
  exact Nat.sub_add_cancel h

abbrev modulus (i : Slot n) := q n i ^ (e n i + 1)
abbrev Values := ∀ i : Slot n, ZMod (modulus n i)

/-- Values of the action of the half-generator on the cyclic level.
The conjugate ideal has complementary values. -/
def Satisfies (c : ℤ) (l : Values n) : Prop := ∀ i, l i ^ 2 - l i + c = 0

theorem complement (c : ℤ) (l : Values n) (h : Satisfies n c l) :
    Satisfies n c (1-l) := by
  intro i
  change (1 - l i) ^ 2 - (1 - l i) + (c:ZMod _) = 0
  rw [show (1 - l i) ^ 2 - (1 - l i) + (c:ZMod _) = l i ^ 2 - l i + (c:ZMod (modulus n i)) by ring, h]
end Level

namespace CMWindow
variable {n p : ℕ} [Fact p.Prime] {δ : ℤ} {ε : ℤˣ}
    {H : Type} [CommGroup H] {D : Prescription GQ H}

def disc (δ : ℤ) (m : ℕ) : ℤ := -(δ.natAbs:ℤ) * m
def c (δ : ℤ) (m : ℕ) : ℤ := (1 - disc δ m) / 4

variable (W : CMWindow n δ ε p D) {m : ℕ} (hm : D.allowed m)

include W hm
theorem congr : 1 - 4 * c δ m ≡ 1 [ZMOD 8] := by
  have h : disc δ m ≡ 1 [ZMOD 8] := (W.split m hm).1
  unfold c Int.ModEq at *
  omega

theorem discriminant : 1 - 4 * c δ m = disc δ m := by
  have h : disc δ m ≡ 1 [ZMOD 8] := (W.split m hm).1
  unfold c Int.ModEq at *
  omega

theorem odd : Odd (δ.natAbs * m) := by
  have h := (W.split m hm).1
  rw [neg_mul, ← Int.natCast_mul] at h
  rw [Nat.odd_iff]
  unfold Int.ModEq at h
  omega

theorem split_one (i : Level.Slot n) :
    @legendreSym (Level.q n i) ⟨Level.prime n i⟩ (1 - 4 * c δ m) = 1 := by
  rw [W.discriminant hm]
  exact ((W.split m hm).2 _ (Level.primes n i).property (Level.prime n i)).trans
    (@legendreSym.at_one (Level.q n i) ⟨Level.prime n i⟩)

theorem nonsquare : ¬IsSquare ((1 - 4 * c δ m : ℤ) : ZMod p) := by
  rw [W.discriminant hm]
  exact (legendreSym.eq_neg_one_iff p).mp (W.inert m hm)

theorem image_square (A : OrderLattice) {x : A.N}
    (he : shellIndex x = δ.natAbs * m) :
    A.ι x ^ 2 = ((1 - 4 * c δ m : ℤ) : A.R) := by
  rw [A.square, he, W.discriminant hm, disc, neg_mul, ← Int.natCast_mul,
    Int.cast_neg, Int.cast_natCast]

omit hm in
theorem fundamental (x : Shell D) : disc δ x.val < -4 ∧ Squarefree (disc δ x.val) := by
  have hx := W.pair x
  have he : δ * ((ε : ℤ) * x.val) = disc δ x.val := by
    have hs := hx.imag
    have hh : (δ * ((ε : ℤ) * x.val)).natAbs = δ.natAbs * x.val := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h,Int.natAbs_mul]
    rw [disc, neg_mul, ← Int.natCast_mul, ← hh, Int.natCast_natAbs,
      abs_of_neg (show δ * ((ε : ℤ) * x.val) < 0 by omega), neg_neg]
  rw [← he]
  refine ⟨hx.imag, ?_⟩
  rw [← Int.squarefree_natAbs, Int.natAbs_mul]
  exact (Nat.squarefree_mul hx.cop).mpr
    ⟨Int.squarefree_natAbs.mpr hx.fixed,Int.squarefree_natAbs.mpr hx.varying⟩

end CMWindow

#print axioms Level.exponent
#print axioms CMWindow.fundamental
end PrimeTwists
