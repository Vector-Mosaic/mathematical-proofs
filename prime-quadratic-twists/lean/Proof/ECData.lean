import ECGeometry

/-!
# Coordinating the endomorphism rings of a single special fibre

At each auxiliary prime a single pairing value is chosen on all of
the supersingular curves. The bases at distinct primes are unrelated.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Matrix Orientations
open scoped Classical WeierstrassCurve NumberField

variable {B : ShortCurve} {n p r : ℕ} [Fact p.Prime] {s : Fibre B p}

theorem residue_unit (s : Fibre B p) (h : ¬ r ∣ 2*n*p) [hp : Fact r.Prime] :
    (r : s.field) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff s.field p]
  intro h'
  apply h
  rw [← (Nat.prime_dvd_prime_iff_eq Fact.out hp.out).mp h']
  exact dvd_mul_left _ _

omit [Fact p.Prime] in
theorem prime_level [hp : Fact r.Prime] (h : ¬ r ∣ 2*n*p) : r.Coprime n :=
  hp.out.coprime_iff_not_dvd.mpr fun h' =>
    h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _)

structure Coordinates (P : FibreList n s) (r : ℕ) [Fact r.Prime] (h : ¬ r ∣ 2*n*p) where
  u : Additive (rootsOfUnity r s.field)
  hu : u ≠ 0
  e : ∀ i, Frame (P.pair i).W r
  normal : ∀ i, Normalized (P.pair i).W (residue_unit s h) u (e i)
  action : ∀ i, Matrices (P.pair i).W (e i)

structure Data (P : FibreList n s) where
  hn : n ≠ 0
  i₀ : P.I
  basis : ∀ i, Module.Basis (Fin 4) ℤ (P.pair i).R
  chart : ∀ (r : ℕ) [Fact r.Prime] (h : ¬ r ∣ 2*n*p), Coordinates P r h

variable {P : FibreList n s}

namespace Data

def order (L : Data P) (i : P.I) : Order (2*n*p) where
  R := (P.pair i).R
  basis := L.basis i
  hm := mul_ne_zero (mul_ne_zero (by decide) L.hn) (Fact.out : Nat.Prime p).ne_zero
  deg x := x.val.degree
  pos := (P.pair i).positive
  rep r _ h := ((L.chart r h).action i).rep.comp (level (P.pair i).T).subtype
  det := by
    intro r hr h x
    rw [Int.cast_natCast]
    exact ((L.chart r h).action i).det x.val
  quotient := by
    intro r hr h x hx
    exact (P.pair i).divide (residue_unit s h) (prime_level h) ((L.chart r h).action i) x hx

def special (L : Data P) : SpecialFibre n s where
  I := P.I
  i₀ := L.i₀
  endo := L.order
  tangent i := (P.pair i).differential
  subgroup i := (P.pair i).onLevel
  image := P.image

end Data
#print axioms Data.order
#print axioms Data.special
end PrimeTwists.Elliptic
