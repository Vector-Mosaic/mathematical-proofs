module

public import PrimeTwists.DegreeWindow
public import PrimeTwists.LevelCoordinate

@[expose] public section

/-!
# Recovering the individual orientation choices from the local equations

The first coordinate is the tangent, followed by the level prime
powers in one fixed order. Each index has its own origin in the product
of unit groups. The moduli and the trace-zero basis stay fixed.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical
open OrientationCube CMWindow

namespace Level
abbrev width (n : ℕ) := n.primeFactors.card + 1
def moduli (n p : ℕ) : Fin (width n) → ℕ :=
  Fin.cases p fun i => LevelCoordinate.modulus (q n i) (e n i)

theorem supported {n p m : ℕ} [hp : Fact p.Prime] (hd : p ∣ m)
    (hN : n.primeFactors ⊆ m.primeFactors) (i : Fin (width n)) :
    ∀ r : ℕ, r.Prime → r ∣ moduli n p i → r ∣ m := by
  cases i using Fin.cases with
  | zero =>
    intro r hr hrp
    rwa [show r = p from (Nat.prime_dvd_prime_iff_eq hr hp.out).mp hrp]
  | succ i =>
    intro r hr hrp
    have h : r ∣ q n i := by
      change r ∣ LevelCoordinate.modulus (q n i) (e n i) at hrp
      unfold LevelCoordinate.modulus at hrp
      split at hrp
      · rename_i he
        rw [he]
        exact hr.dvd_of_dvd_pow hrp
      · exact hr.dvd_of_dvd_pow hrp
    have he := (Nat.prime_dvd_prime_iff_eq hr (prime n i)).mp h
    rw [he]
    exact Nat.dvd_of_mem_primeFactors (hN (primes n i).property)
end Level

structure TangentBasis (p : ℕ) (K : Type) [Field K] where
  large : 2 < p
  ρ : K
  nz : ρ ≠ 0
  neg : ρ ^ p = -ρ

variable {n p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [Algebra (ZMod p) K] [IsAlgClosed K] {δ : ℤ} {ε : ℤˣ}
    {H : Type} [CommGroup H] {D : Prescription GQ H}

namespace CMWindow
open Level

variable (W : CMWindow n δ ε p D) (b : TangentBasis p K)
  {m : ℕ} (hm : D.allowed m)

def factors : ∀ i, LocalFactor (moduli n p i) :=
  Fin.cases (LocalFactor.lie (ℓ:=p) (K:=K) b.large (W.nonsquare hm) b.nz b.neg)
    fun i => LevelCoordinate.factor (prime n i) (e n i) (c δ m) (W.congr hm) (W.split_one hm i)

theorem origins :
    ∃ z : U (moduli n p), ∀ x : U (moduli n p),
      (∀ i, (W.factors b hm i).allowed (x i)) ↔
        ∃! β : Labels (width n), coord (moduli n p) z β = x :=
  realize _ (fun i => (W.factors b hm i).large)
    (fun i => (W.factors b hm i).allowed) (fun i => (W.factors b hm i).choices)

def base := (W.origins b hm).choose
def tuple (β : Labels (width n)) : U (moduli n p) := coord _ (W.base b hm) β

theorem tuple_inj : Function.Injective (W.tuple b hm) :=
  coord_injective _ (fun i => (W.factors b hm i).large) _

theorem tuple_allowed (β : Labels (width n)) (i : Fin (width n)) :
    (W.factors b hm i).allowed (W.tuple b hm β i) :=
  (((W.origins b hm).choose_spec _).mpr ⟨β,rfl,fun _ h => W.tuple_inj b hm h⟩) i

def decode (β : Labels (width n)) : K × Values n :=
  (LieCoordinate.decode (ℓ:=p) b.ρ (W.tuple b hm β 0),
    fun i => LevelCoordinate.decode (q n i) (e n i) (W.tuple b hm β i.succ))

theorem decode_injective : Function.Injective (W.decode b hm) := by
  intro β γ he
  obtain ⟨ht,hl⟩ := Prod.mk.inj he
  apply W.tuple_inj b hm
  funext i
  cases i using Fin.cases with
  | zero => exact LieCoordinate.decode_injective (ℓ:=p) b.ρ b.nz ht
  | succ j =>
    exact LevelCoordinate.decode_injOn (prime n j) (e n j) (c δ m)
      (W.congr hm) (W.split_one hm j) (W.tuple_allowed b hm β j.succ)
      (W.tuple_allowed b hm γ j.succ) (congrFun hl j)

theorem tangent_root (β : Labels (width n)) :
    (W.decode b hm β).1 ^ 2 = algebraMap (ZMod p) K ((1 - 4 * c δ m : ℤ) : ZMod p) :=
  LieCoordinate.decode_square (ℓ:=p) b.ρ b.nz (W.tuple_allowed b hm β 0)

theorem level_roots (β : Labels (width n)) :
    Satisfies n (c δ m) (W.decode b hm β).2 := by
  intro j
  have ha := W.tuple_allowed b hm β j.succ
  have ht := (LevelCoordinate.factor_allowed (prime n j) (e n j)
    (c δ m) (W.congr hm) (W.split_one hm j) _).mp ha
  obtain ⟨z,hz,he⟩ := ht
  change LevelCoordinate.decode (q n j) (e n j) (W.tuple b hm β j.succ) ^ 2 -
    LevelCoordinate.decode (q n j) (e n j) (W.tuple b hm β j.succ) + (c δ m:ZMod _) = 0
  rw [LevelCoordinate.decode_label (prime n j) (e n j) he.symm]
  have h : (Orientations.generatorPolynomial (c δ m) z : ZMod (modulus n j)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, modulus, Nat.cast_pow]
    exact hz
  simpa only [Orientations.generatorPolynomial, Int.cast_add, Int.cast_sub, Int.cast_pow] using h

end CMWindow
#print axioms CMWindow.decode_injective
#print axioms CMWindow.tangent_root
#print axioms CMWindow.level_roots
end PrimeTwists
