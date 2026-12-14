import ECLiftLabels
import ECOnRep

/-!
# Recovering the level correspondence at inert primes

The same set of geometric pairs works for every inert discriminant.
The order of the subgroup can have repeated factors. The maps to the
principal class are transported through the two chosen isomorphisms.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

variable {ρ : 𝓞 F.K →+* K} {D : Family K F ρ}

namespace Deuring
variable (H : Deuring D) (P Q : Pair K n) (a : Oriented P F ρ) (b : Oriented Q F ρ)

theorem toward (I : F.A) (ha : H.index P a = ClassGroup.mk0 I)
    (hb : H.index Q b = 1) :
    ∃ e : Isogeny P.W.toAffine Q.W.toAffine, e.degree = Ideal.absNorm I.val ∧
      Intertwines (F := F) (underlying P a) (underlying Q b) e := by
  obtain ⟨d,hd,hd'⟩ := H.spec P a
  obtain ⟨e,he,he'⟩ := H.spec Q b
  obtain ⟨w,hw,hi,_⟩ := D.inclusion I (H.index Q b) (H.index P a) (by rw [ha,hb,mul_one])
  exact ⟨e.dual.comp (w.comp d),
    by rw [degree_comp,degree_comp,degree_dual,he,hd,hw,one_mul,mul_one],
    (hd'.trans hi).trans (he'.inverse he)⟩

variable [NeZero n] [IsAlgClosed K]

theorem all (hn : (n : K) ≠ 0) (hs : SplitField n F)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (i : F.Pic) :
    ∃ (j : Index K n) (f : Oriented (representative j) F ρ),
      ((representative j).onLevel.comp f.val).toIntAlgHom = q ∧
      H.index (representative j) f = i := by
  obtain ⟨T,ht,hl,_⟩ := unique_line (D.action i) hs hn q
  let A : Pair K n := ⟨D.W i,T,ht,H.supersingular i⟩
  obtain ⟨j,b,hb,hq,e,he,hi⟩ := on_representative (F := F) A (D.action i) q hl
  let f : Oriented (representative j) F ρ := ⟨b,hb.trans (D.type i)⟩
  refine ⟨j,f,hq,?_⟩
  exact (H.lift _ (representative j).ss _ f.property).unique (H.spec _ f)
    ⟨e.dual,e.degree_dual.trans he,hi.inverse he⟩

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
  {ρ' : 𝓞 F.K →+* s.field} {D' : Family s.field F ρ'}
  {v : Values n s} {Y : Packet n F → s.points}

omit [NeZero n] in
theorem evaluated (G : Deuring D')
    (hv : Evaluates D' v Y) (P : Pair s.field n) (a : Oriented P F ρ') :
    v.atPair P.W P.T = Y ((P.onLevel.comp a.val).toIntAlgHom,G.index P a) := by
  obtain ⟨e,he,hi⟩ := G.spec P a
  rw [← v.iso _ _ e he]
  exact hv _ _ _ (preserved_order e (by rw [he]; exact Nat.coprime_one_left n) P.T P.ht)
    (hi.maps (line P a))

theorem with_level (G : Deuring D') (hn : (n : s.field) ≠ 0) (hs : SplitField n F)
    (hc : p.Coprime n) (X : Packet n F → Tate.Points B.model)
    (hv : Evaluates D' v (fun u => s.red (X u))) :
    Nonempty (Lifting (v.full hc) F ρ' X) := by
  let L : Labels (v.full hc) F ρ' := fun i f => G.index (representative i) f
  refine ⟨⟨L,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨q,i⟩
    obtain ⟨j,f,hq,hc'⟩ := G.all hn hs q i
    exact ⟨j,f,Prod.ext hq hc'⟩
  · intro i j f g h
    exact rep_eq (G.pair_eq (representative i) (representative j) f g hn hs
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  · intro i f g
    rw [Prod.ext_iff]
    exact G.same (representative i) f hn hs g
  · intro i f
    exact G.evaluated hv (representative i) f
  · intro I _ _ i j f g _ hi hj
    exact G.toward (representative i) (representative j) f g I hi hj

end Deuring

#print axioms Deuring.all
#print axioms Deuring.with_level
end PrimeTwists.Elliptic
