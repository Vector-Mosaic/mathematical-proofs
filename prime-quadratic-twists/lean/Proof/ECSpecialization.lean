import ECInert
import ECField
import ECFinite
import ECFixed
import ECSplit

/-!
# One specialization hypothesis on geometric pairs

At each good place a common reduced parametrization evaluates cyclic
pairs. For the inert correspondence the indexing set is the actual
quotient of supersingular pairs by isomorphism. Its finiteness and
nonemptiness and the field of definition of every reduced value are
deduced here. The split part specifies the maps from ideal inclusions,
without a Galois action formula.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti
open scoped Classical WeierstrassCurve NumberField

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}

def Values.full [NeZero n] (v : Values n s) (hc : p.Coprime n) : FibreList n s where
  I := Index s.field n
  fin := by
    have : Finite (Index s.field n) := finite_index (p := p)
    exact Fintype.ofFinite _
  pair := representative
  image i := v.small hc (representative i)

def Values.allPairs (v : Values (conductor B) s) (hc : p.Coprime (conductor B)) :
    FibreList (conductor B) s :=
  let _ : NeZero (conductor B) := ⟨conductor_ne B⟩
  v.full hc

/-- Compatibility with good reduction of individual CM pairs. The
inert clause is the oriented Deuring correspondence, including the
isogenies from ideal inclusions. At a split prime we only require
specialization of the CM actions and inclusion maps. -/
structure Specializes (v : Values (conductor B) s) (hc : p.Coprime (conductor B))
    (τ : Canonical.Types) (X : Images) : Prop where
  inert : ∀ F : Domain, SplitField (conductor B) F →
    legendreSym p (NumberField.discr F.K) = -1 →
    Nonempty (Lifting (v.allPairs hc) F (residue s F (τ F)) (fun u => X B F u.1 u.2))
  split : ∀ F : Domain, SplitField (conductor B) F →
    kroneckerSym (NumberField.discr F.K) p = 1 →
    ∀ (q : 𝓞 F.K →ₐ[ℤ] ZMod (conductor B)) (g : GQ),
    Nonempty (AtSplit v F (residue s F (g.toAlgHom.comp (τ F)))
      (fun i => s.red (Tate.act B.model g (X B F q i))))

/-- The exceptional integer is chosen before the prime, the place and
all CM fields. A single function of individual algebraic class images
is used throughout. -/
def CMAt (B : ShortCurve) (τ : Canonical.Types) (X : Images) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
    p.Coprime b → ∀ hc : p.Coprime (conductor B), 3 < p →
      ∃ v : Values (conductor B) s, Specializes v hc τ X

namespace CMAt
variable {τ : Canonical.Types} {X : Images}

theorem inert (h : CMAt B τ X) : InertAt B τ X := by
  obtain ⟨b,hb,hs⟩ := h
  refine ⟨b,hb,?_⟩
  intro p hp s h₁ h₂ h₃
  obtain ⟨v,hv⟩ := hs p s h₁ h₂ h₃
  refine ⟨v.allPairs h₂,?_,hv.inert⟩
  obtain ⟨F,hF,hi,⟨u⟩⟩ := inert_packet (conductor_ne B) h₂ h₃
  obtain ⟨H⟩ := hv.inert F hF hi
  obtain ⟨i,_⟩ := H.onto u
  exact ⟨i⟩

theorem split (h : CMAt B τ X) : FrobeniusAt B X := by
  intro F hF q
  obtain ⟨b,hb,hs⟩ := h
  refine ⟨b.primeFactors ∪ (conductor B).primeFactors ∪ Finset.range 4,?_⟩
  intro p hp s ha hi g
  simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at ha
  have h₁ := hp.out.coprime_iff_not_dvd.mpr fun d =>
    ha.1.1 (Nat.mem_primeFactors.mpr ⟨hp.out,d,hb⟩)
  have h₂ := hp.out.coprime_iff_not_dvd.mpr fun d =>
    ha.1.2 (Nat.mem_primeFactors.mpr ⟨hp.out,d,conductor_ne B⟩)
  obtain ⟨v,hv⟩ := hs p s h₁ h₂ ha.2
  obtain ⟨R⟩ := hv.split F hF hi q g
  exact R.permutation h₂ ha.2 hi

theorem reduction (h : CMAt B τ X) : ReductionAt B τ X := inert_reduction h.inert
end CMAt

abbrev CM (τ : Canonical.Types) (X : Images) : Prop := ∀ B, CMAt B τ X

namespace CM
variable {τ : Canonical.Types} {X : Images}

theorem split (h : CM τ X) : FrobeniusLaw X := fun B => (h B).split
theorem reduction (h : CM τ X) : ReductionLaw τ X := fun B => (h B).reduction
end CM

#print axioms CM.split
#print axioms CM.reduction
end PrimeTwists.Elliptic
