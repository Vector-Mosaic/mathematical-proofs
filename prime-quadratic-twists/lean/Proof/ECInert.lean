import ECClass
import ECFour
import ECMatrix

/-!
# The reduction model from actual elliptic curves

The rank-four orders and all integral, symplectic Tate data are
consequences. At the geometric boundary only the lifting theorem and
specialization of CM pairs and their isogenies remain.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical Orientations
open scoped Classical WeierstrassCurve NumberField

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}

theorem coordinates (P : FibreList n s) (r : ℕ) [Fact r.Prime] (h : ¬ r ∣ 2*n*p) :
    Nonempty (Coordinates P r h) := by
  have hr := residue_unit s h
  obtain ⟨u,hu⟩ := primitive hr
  choose e he using fun i => frame_normalized (P.pair i).W hr u hu
  exact ⟨u,hu,e,he,fun i => Classical.choice (matrices _ hr (e i))⟩

theorem data (P : FibreList n s) (hn : n ≠ 0) (i₀ : P.I) : Nonempty (Data P) := by
  have hp : Nat.Prime p := Fact.out
  have hN : 2*n*p ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hn) hp.ne_zero
  obtain ⟨r,h,hr⟩ := Nat.exists_infinite_primes (2*n*p+1)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨C⟩ := coordinates P r (fun hd => (Nat.not_succ_le_self _)
    (h.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd)))
  refine ⟨hn,i₀,fun i => Classical.choice ?_,fun r _ h => Classical.choice (coordinates P r h)⟩
  obtain ⟨x,y,hxy⟩ := (P.pair i).ss
  obtain ⟨b⟩ := four_basis (C.action i) hxy
  exact level_basis (P.pair i).T (P.pair i).ht hn b

theorem inert_reduction {τ : Canonical.Types} {X : Images} (h : InertAt B τ X) :
    ReductionAt B τ X := by
  obtain ⟨b,hb,hl⟩ := h
  refine ⟨b,hb,?_⟩
  intro p hp s hc hn h3
  obtain ⟨P,⟨i₀⟩,hP⟩ := hl p s hc hn h3
  obtain ⟨L⟩ := data P (conductor_ne B) i₀
  refine ⟨L.special,?_⟩
  intro F hs hi
  obtain ⟨H⟩ := hP F hs hi
  exact ⟨L.classification H⟩

#print axioms coordinates
#print axioms data
#print axioms inert_reduction
end PrimeTwists.Elliptic
