module

public import PrimeTwists.GenusAction
public import PrimeTwists.TwistReduction
public import PrimeTwists.FrobeniusSquare
public import PrimeTwists.TateIntegral
public import PrimeTwists.TateReductionPlace

@[expose] public section

/-!
# One place of good reduction and the finite group over the quadratic residue field

The auxiliary prime used to bound torsion is fixed once. For a varying
genus point we need only the Galois action on that point, not a uniform
identification of its field or of all the class points with that field.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve
open TateReduction WeierstrassCurve IsLocalRing

/-- A chosen extension of the p-adic place equipped with our arithmetic
Frobenius lift and a good integral equation at that place. -/
structure Fibre (E : ShortCurve) (p : ℕ) [Fact p.Prime] where
  odd : p ≠ 2
  Γ : Type
  [valueGroup : LinearOrderedCommGroupWithZero Γ]
  v : Valuation Tate.K Γ
  above : v (p : Tate.K) < 1
  congr : ∀ x, v x ≤ 1 → v (frob p x - x ^ p) < 1
  [char : CharP (ResidueField v.valuationSubring) p]
  [alg : Algebra (ZMod p) (ResidueField v.valuationSubring)]
  [integral : WeierstrassCurve.IsIntegral v.valuationSubring (E.model⁄Tate.K)]
  [good : (integralModel v.valuationSubring (E.model⁄Tate.K)).IsElliptic]
  C : WeierstrassCurve (ZMod p)
  [elliptic : C.IsElliptic]
  eqn : (integralModel v.valuationSubring (E.model⁄Tate.K)).map (residue _) =
    C.baseChange (ResidueField v.valuationSubring)

attribute [instance] Fibre.valueGroup Fibre.char Fibre.alg
  Fibre.integral Fibre.good Fibre.elliptic

namespace Fibre
variable {E : ShortCurve} {p : ℕ} [hp : Fact p.Prime] (s : Fibre E p)
abbrev field := ResidueField s.v.valuationSubring
abbrev points := (s.C⁄s.field).toAffine.Point

instance closed : IsAlgClosed s.field := residue_closed s.v
theorem two_ne : (2 : s.field) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff s.field p]
  exact fun h => s.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)

abbrev red : Tate.Points E.model →+ s.points := reduce E.model s.v s.C s.eqn
abbrev F : s.points ≃+ s.points := frobeniusPoints s.C
abbrev small := squareFixed s.C s.field
abbrev source := s.small.comap s.red

theorem congr_card : ∀ x, s.v x ≤ 1 →
    s.v (frob p x - x ^ Fintype.card (ZMod p)) < 1 := by
  simpa only [ZMod.card] using s.congr

theorem equivariant (Y : Tate.Points E.model) :
    s.F (s.red Y) = s.red (Tate.act E.model (frob p) Y) :=
  (frobeniusPoints_apply s.C _).trans
    (reduce_equivariant E.model s.v s.C s.eqn (frob p) s.congr_card Y)

theorem faithful (Y : Tate.Points E.model) (j : ℕ)
    (h : (2^j:ℕ) • Y = 0) (hz : s.red Y = 0) : Y = 0 :=
  reduce_injective_torsion E.model s.v s.C s.eqn s.two_ne j Y h hz

theorem mem_source {Y : Tate.Points E.model} (hy : Tate.act E.model (frob p ^ 2) Y = Y) :
    Y ∈ s.source := by
  change s.F (s.F (s.red Y)) = s.red Y
  rw [s.equivariant, s.equivariant, ← Tate.act_mul, ← sq, hy]

def onSource : s.source →+ s.small :=
  (s.red.comp s.source.subtype).codRestrict s.small fun x => x.property

theorem onSource_order (x : s.source) :
    addOrderOf (s.onSource x) = addOrderOf (s.red x) :=
  (addOrderOf_injective s.small.subtype s.small.subtype_injective (s.onSource x)).symm

theorem positive_order {Y : Tate.Points E.model} (hy : Y ∈ s.source) :
    0 < addOrderOf (s.red Y) := by
  rw [← s.onSource_order ⟨Y,hy⟩]
  exact addOrderOf_pos _


/-- Away from a finite set, the actual chosen Frobenius has a place with
this residue action and the rational equation is already good there. -/
theorem away (E : ShortCurve) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ p : ℕ, ∀ [Fact p.Prime], p.Coprime M → Nonempty (Fibre E p) := by
  obtain ⟨n, hn, hn'⟩ := Tate.good_reduction_away.{0} E.model
  refine ⟨n*2, by positivity, ?_⟩
  intro p hp hc
  obtain ⟨hc, h2⟩ := Nat.coprime_mul_iff_right.mp hc
  have ho : p ≠ 2 := fun h => hp.out.coprime_iff_not_dvd.mp h2 (h ▸ dvd_refl _)
  obtain ⟨hi, hg, C, he, heq⟩ := hn' p hc (valuation p) (valuation_prime p)
  exact ⟨{ odd := ho, Γ := (place p).ValueGroup, v := valuation p
           above := valuation_prime p, congr := valuation_frob p
           integral := hi, good := hg, C := C, elliptic := he, eqn := heq }⟩

theorem some_fibre (E : ShortCurve) :
    ∃ (p : ℕ) (_hp : Fact p.Prime), Nonempty (Fibre E p) := by
  obtain ⟨M, hM, h⟩ := away E
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes (M+1)
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, ⟨hp⟩, h p (hp.coprime_iff_not_dvd.mpr (fun hd =>
    not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hd) hgt))⟩


/-- A rational point gives a point over the prime field. -/
abbrev rational (P : E.model.toAffine.Point) : s.C.toAffine.Point :=
  reduced E.model s.v s.C s.eqn (frob p) s.congr_card P

theorem specializes (P : E.model.toAffine.Point) (j : ℕ) :
    Nonempty ((Tate.tower E.model P).action.Specialization j (frob p) (s.rational P)
      s.points) :=
  ⟨(goodReduction E.model s.v s.C s.eqn (frob p) s.congr_card s.two_ne P).specialization j⟩

/-- At a common place the twisting map identifies the two point orders.
Finitely many primes suffice to exclude incompatible models, independently
of the order sought and of the detecting prime. -/
theorem twist_away (E : ShortCurve) {d : ℤ} (hd : (d : ℚ) ≠ 0)
    (q : QuadraticAction d) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ p : ℕ, ∀ [Fact p.Prime], p.Coprime M →
      ∀ s : Fibre E p, ∃ t : Fibre (E.twist d hd) p, ∀ P,
        addOrderOf (s.red (Tate.twistEquiv E hd q (Tate.rational _ P))) =
          addOrderOf (t.rational P) := by
  obtain ⟨n, hn, hg⟩ := Tate.good_reduction_away.{0} (E.twist d hd).model
  refine ⟨n*d.natAbs, mul_ne_zero hn (Int.natAbs_ne_zero.mpr q.nonzero), ?_⟩
  intro p hp hc s
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨hi, hh, C, he, eqn⟩ := hg p h1 s.v s.above
  let t : Fibre (E.twist d hd) p := {
    odd := s.odd
    Γ := s.Γ
    v := s.v
    above := s.above
    congr := s.congr
    integral := hi
    good := hh
    C := C
    elliptic := he
    eqn := eqn }
  exact ⟨t, Tate.twist_reduced_order E hd q s.v (Tate.int_unit_of_coprime s.v s.above h2)
    s.C s.eqn C eqn (frob p) s.congr_card⟩

end Fibre
#print axioms Fibre.twist_away
#print axioms Fibre.specializes
#print axioms Fibre.equivariant
#print axioms Fibre.mem_source
#print axioms Fibre.faithful
#print axioms Fibre.positive_order
#print axioms Fibre.away
#print axioms Fibre.some_fibre
end PrimeTwists
