import SectionAtlasCover
import OrbitOrder

/-!
# Finite class counts turn coverage into unique coverage

Each branch contributes one soluble orbit. If all orbits occur and the
number of orbits is unchanged, no branches can have merged.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

abbrev Classes (a : Y K) :=
  SolubleClasses (scale 4 a 0) (scale 4 a 1) (scale 4 a 2) (scale 4 a 3)

abbrev Orbits (K : Type) [Field K] := Quotient (MulAction.orbitRel (G K) (Mat K))

def orbit (B : Mat K) : Orbits K := Quotient.mk _ B

omit [CompleteSpace K] in
theorem orbit_eq {B C : Mat K} : orbit B = orbit C ↔ ∃ g : G K, g • B = C := by
  rw [eq_comm,orbit,orbit,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]

variable {a : Y K} {P : Patch K}

theorem representatives {s : Set (Mat K)} (hb : BoundedBy s a) (hf : Finite (Classes a)) :
    ∃ R : Fin (Nat.card (Classes a)) → Mat K,
      (∀ i, R i ∈ s ∧ invariant (pack (R i)) = scale 4 a ∧ Soluble (R i)) ∧
      ∀ B : Mat K, invariant (pack B) = scale 4 a → Soluble B → ∃ i, ∃ g : G K, g • R i = B := by
  have H (q : Classes a) : ∃ B : Mat K, B ∈ s ∧ invariant (pack B) = scale 4 a ∧
      Soluble B ∧ orbit B = q.val := by
    obtain ⟨B,hq,hl,hs⟩ := q.property
    have h := (label_iff (a:=a)).mpr hl
    obtain ⟨g,hg⟩ := hb B h hs
    exact ⟨g • B,hg,(Glue.Packet.label_point g B).trans h,soluble_smul hs g,
      (orbit_eq.mpr ⟨g,rfl⟩).symm.trans hq⟩
  choose R hR using H
  let e := Finite.equivFin (Classes a)
  refine ⟨fun i => R (e.symm i),fun i => ?_,fun B hl hs => ?_⟩
  · obtain ⟨hm,hl,hs,_⟩ := hR (e.symm i)
    exact ⟨hm,hl,hs⟩
  · let q : Classes a := ⟨orbit B,B,rfl,label_iff.mp hl,hs⟩
    refine ⟨e q,orbit_eq.mp ?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact (hR q).2.2.2

theorem cover_of_reaches (h : P.Reaches a) (hf : Finite (Classes a))
    (hc : Nat.card (Classes a) = P.n)
    (he : ∀ i, invariant (P.σ i a) = scale 4 a)
    (hs : ∀ i, Soluble (P.rep i a)) : P.Covers a := by
  have hl (i : Fin P.n) : label (P.rep i a) = params a := by
    apply label_iff.mp
    rw [Patch.rep,LinearEquiv.apply_symm_apply,he]
  let f : Fin P.n → Classes a := fun i => ⟨orbit (P.rep i a),_,rfl,hl i,hs i⟩
  have hsur : Function.Surjective f := by
    rintro ⟨q,B,hq,hB,hB'⟩
    obtain ⟨i,hi⟩ := h B (label_iff.mpr hB) hB'
    exact ⟨i,Subtype.ext ((orbit_eq.mpr hi).trans hq)⟩
  have hinj : Function.Injective f :=
    (Finite.injective_iff_surjective_of_equiv (Finite.equivFinOfCardEq hc).symm).mpr hsur
  intro B hB hB'
  obtain ⟨i,hi⟩ := h B hB hB'
  exact ⟨i,hi,fun j hj => hinj (Subtype.ext ((orbit_eq.mpr hj).trans (orbit_eq.mpr hi).symm))⟩

variable [CharZero K]

theorem stab_card (hg : Good a) {B : Mat K} (hl : invariant (pack B) = scale 4 a) :
    Nat.card (MulAction.stabilizer (G K) B) = LocalMass.order (modelAt a) :=
  Orbit.stab_order (label_iff.mp hl) hg.1 hg.2

theorem order_pos (hg : Good a) : 0 < LocalMass.order (modelAt a) := by
  rw [LocalMass.order_classify _ hg.1]
  split_ifs <;> decide

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.cover_of_reaches
