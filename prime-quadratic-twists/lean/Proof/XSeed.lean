import XPacket
import XSheet
import XInfinite
import XCurve
import XFibre

/-!
# A certified seed for the curve of conductor 11

No hypothesis on the analytic order, modularity of elliptic curves
or rank is needed. Even order at the good prime 103 contradicts
the absence of rational 2-torsion if the genus sum has finite order.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors

private def mapAt (n : ℕ) (h : n = 11) : Parameter E n := h.symm ▸ param11

def parameter : Parameter E (conductor E) := mapAt _ conductor_eq

private theorem evaluate (n : ℕ) [NeZero n] (h : n = 11) (s : Fibre E 103)
    (F : Domain) (hd : NumberField.discr F.K = -39)
    (hs : SplitField n F) (q : 𝓞 F.K →ₐ[ℤ] ZMod n)
    (α : 𝓞 F.K) (ha : α^2 = 5*α - 16) (hn : (Algebra.norm ℤ α).natAbs = 16)
    (hq : q α = -1) (hρ : residue s F (embeddings F) (3+2*α) = 0)
    (hπ : Ideal.absNorm (Ideal.span {3+2*α}) = 103)
    (χ : F.Pic →* ℤˣ) (hχ : ∀ I : F.A, Ideal.absNorm I.val = 2 → χ (ClassGroup.mk0 I) = -1) :
    let Y := s.red (∑ i, (χ i : ℤ) • (mapAt n h).images F q i)
    (6:ℕ) • Y = 0 ∧ (3:ℕ) • Y ≠ 0 := by
  subst n
  exact packet s F hd hs q α ha hn hq hρ hπ χ hχ

theorem seed_at (s : Fibre E 103) : ∃ S : Sheet E (-3) 13, addOrderOf (S.value parameter.system) = 0 := by
  obtain ⟨S,α,_,ha,hn,hq,hρ,hπ⟩ := sheet39 E conductor_eq s
  have hd : NumberField.discr S.F.K = -39 := S.disc.trans (by decide)
  have hs : SplitField (conductor E) S.F := by
    rw [SplitField,S.disc]
    exact ⟨S.h.imag,S.h.split⟩
  have hv : (6:ℕ) • s.red (S.value parameter.system) = 0 ∧
      (3:ℕ) • s.red (S.value parameter.system) ≠ 0 := by
    unfold Sheet.value Sheet.points
    rw [parameter.system_eq]
    exact evaluate (conductor E) conductor_eq s S.F hd hs S.quotient α ha hn hq hρ hπ
      S.genus (genus39 S)
  exact ⟨S,infinite_order S _ parameter.specialize.cm.split s hv.1 hv.2 no_two⟩

theorem seed : ∃ S : Sheet E (-3) 13, addOrderOf (S.value parameter.system) = 0 :=
  seed_at fibre103

#print axioms seed
end PrimeTwists.Marked11
