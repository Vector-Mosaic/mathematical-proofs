import KDWheelIndex

/-!
# Numbering the lines of a plane

A linear identification with the quadratic field transports its projective
multiplicative quotient to the one-dimensional subspaces of the plane.
-/
noncomputable section
namespace PrimeTwists.Descent
open Module Submodule

abbrev KDLine (q : ℕ) [Fact q.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod q) V] :=
  {L : Submodule (ZMod q) V // finrank (ZMod q) L = 1}

namespace Wheel

variable {q : ℕ} [Fact q.Prime] {K V : Type*} [Field K] [Algebra (ZMod q) K]
  [AddCommGroup V] [Module (ZMod q) V]

theorem Index.numbering (I : Index q K) (e : K ≃ₗ[ZMod q] V) :
    ∃ w : ZMod (q+1) ≃ KDLine q V, ∀ u : Kˣ,
      (w (I.val u)).val = ZMod q ∙ (e (u : K)) := by
  let L : Kˣ → KDLine q V := fun u =>
    ⟨ZMod q ∙ (e (u : K)), finrank_span_singleton (e.map_ne_zero_iff.mpr u.ne_zero)⟩
  have heq (u v : Kˣ) : L u = L v ↔ I.val u = I.val v := by
    rw [I.eq_iff]
    constructor
    · intro h
      have hm : e (v : K) ∈ (L u).val := by
        rw [h]
        exact mem_span_singleton_self _
      obtain ⟨a,ha⟩ := mem_span_singleton.mp hm
      exact ⟨a,e.injective (by rw [map_smul, ha])⟩
    · rintro ⟨a,ha⟩
      apply Subtype.ext
      apply eq_of_le_of_finrank_eq _ ((L u).property.trans (L v).property.symm)
      rw [span_singleton_le_iff_mem]
      have hn : a ≠ 0 := by
        rintro rfl
        exact v.ne_zero (by simpa using ha.symm)
      apply mem_span_singleton.mpr
      refine ⟨a⁻¹, ?_⟩
      rw [← ha, map_smul, inv_smul_smul₀ hn]
  have hsurj : Function.Surjective L := by
    intro P
    have : Module.Finite (ZMod q) P.val :=
      Module.finite_of_finrank_pos (by rw [P.property]; decide)
    have hP : P.val ≠ ⊥ := fun h =>
      one_ne_zero (P.property.symm.trans (Submodule.finrank_eq_zero.mpr h))
    obtain ⟨v,hv,hne⟩ := exists_mem_ne_zero_of_ne_bot hP
    obtain ⟨x,rfl⟩ := e.surjective v
    let u := Units.mk0 x (e.map_ne_zero_iff.mp hne)
    refine ⟨u, Subtype.ext (eq_of_le_of_finrank_eq ?_ ((L u).property.trans P.property.symm))⟩
    exact (span_singleton_le_iff_mem _ _).mpr hv
  choose s hs using I.surj
  let w := fun i => L (s i)
  have hcomp (u : Kˣ) : w (I.val u) = L u := (heq _ _).mpr (hs _)
  have hw : Function.Bijective w := by
    constructor
    · intro i j h
      exact (hs i).symm.trans (((heq _ _).mp h).trans (hs j))
    · intro P
      obtain ⟨u,rfl⟩ := hsurj P
      exact ⟨_,hcomp u⟩
  exact ⟨Equiv.ofBijective w hw, fun u => congrArg Subtype.val (hcomp u)⟩

#print axioms Index.numbering
end Wheel
end PrimeTwists.Descent
