module

public import PrimeTwists.CMChar
public import PrimeTwists.CMFrobenius

@[expose] public section

/-!
# From the CM action at split primes to the genus action

For Frobenius at a good split prime, classical CM gives translation by
the ideal class of a prime above it. Both possible classes are represented
by ideals of that prime norm. Recover the sign by principal ideal arithmetic,
then realize the action of any element fixing the quadratic field by a
conjugate of one such Frobenius on the finite set of class images.
-/

noncomputable section
namespace PrimeTwists.CM.Representatives
open TauCeti
open scoped NumberField nonZeroDivisors
variable {D d : ℤ} {J : Type} [CommGroup J] {degree : J → ℤ}
  (R : Representatives D d J degree)

/-- An input on individual images, stated without a genus character.
A conjugate lift can use the prime on the other side of the split pair. -/
def SplitAction (B : ShortCurve) (f : J → Tate.Points B.model) : Prop :=
  ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → kroneckerSym (D*d) p = 1 →
    ∀ h : GQ, ∃ (c : J) (P : (Ideal (𝓞 R.K))⁰), Ideal.absNorm P.val = p ∧
      ClassGroup.mk0 P = R.classes c ∧
      ∀ i, Tate.act B.model (h * frob p * h⁻¹) (f i) = f (c * i)

theorem sign (qD : QuadraticAction D) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hc : ¬ (p : ℤ) ∣ D) (c : J) (P : (Ideal (𝓞 R.K))⁰)
    (hn : Ideal.absNorm P.val = p) (he : ClassGroup.mk0 P = R.classes c) :
    R.character c = qD.χ (frob p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hw : R.weight P = (qD.χ (frob p) : ℤ) := by
    rw [weight, hn, kroneckerSym_eq_legendreSym D p ho, qD.at_frob hp ho hc]
  apply Units.ext
  change R.weight (R.rep c) = _
  exact (R.same P c he (by rw [hw]; exact (qD.χ (frob p)).ne_zero)).symm.trans hw

theorem reciprocity [Fintype J] (qD : QuadraticAction D) (qd : QuadraticAction d)
    (B : ShortCurve) (f : J → Tate.Points B.model) (hs : R.SplitAction B f) :
    ∀ g : GQ, qD.χ g = qd.χ g →
      ∃ c : J, R.character c = qD.χ g ∧ ∀ i, Tate.act B.model g (f i) = f (c * i) := by
  intro g hg
  obtain ⟨S,hS⟩ := hs
  obtain ⟨p,h,hp,havoid,hD,hd,hmatch⟩ := CMFrobenius.match_finite qD qd B f
    (insert 2 (S ∪ (D*d).natAbs.primeFactors)) g
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at havoid
  obtain ⟨ho, hn, hnc⟩ := havoid
  have hc : ¬ (p : ℤ) ∣ D*d := fun hz =>
    hnc (Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp hz,Int.natAbs_ne_zero.mpr R.imag.ne⟩)
  let : Fact p.Prime := ⟨hp⟩
  have hsplit : kroneckerSym (D*d) p = 1 := by
    rw [kroneckerSym_eq_legendreSym _ p ho, ← qD.mul_at_frob qd hp ho hc,
      MonoidHom.mul_apply, hD, hd, hg, Units.val_mul]
    rcases Int.units_eq_one_or (qd.χ g) with he | he <;> norm_num [he]
  obtain ⟨c, P, hnorm, he, hf⟩ := hS p hp hn hsplit h
  exact ⟨c, (R.sign qD hp ho (fun hz => hc (dvd_mul_of_dvd_left hz d)) c P hnorm he).trans hD,
    fun i => (hmatch i).symm.trans (hf i)⟩

#print axioms sign
#print axioms reciprocity
end PrimeTwists.CM.Representatives
