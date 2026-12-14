module

public import PrimeTwists.ReductionModel

@[expose] public section

/-!
# The input on CM pairs, before choosing orientations

At one discriminant the input concerns honest ring embeddings of the
maximal order, with no choice of tangent in their equivalence relation.
The map takes an embedding to its associated CM pair. The fibres are
conjugacy by an order unit, allowing the quadratic involution as well.
The level action is read only for embeddings of the initial tangent type.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve
open Orientations CMWindow

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p} {n : ℕ} {δ : ℤ}

abbrev EmbeddingAt (M : ReductionModel n δ s) (m : ℕ) (i : M.I) :=
  CMOrder (c δ m) →ₐ[ℤ] (M.A i).R

/-- Conjugacy on all elements of the order. -/
def Related {A : OrderLattice} {a : ℤ} (f g : CMOrder a →ₐ[ℤ] A.R) : Prop :=
  ∃ u : A.Rˣ, ∀ z, f z = (u : A.R) * g z * ↑u⁻¹

/-- The unordered lifting correspondence at one fixed residue place.
The pair carries an underlying cyclic subgroup. Its level values are
read on the chosen half-generator. -/
structure Unordered (M : ReductionModel n δ s) (m : ℕ) where
  Pairs : Type
  lift : ∀ i, EmbeddingAt M m i → Pairs
  onto : ∀ y, ∃ i f, lift i f = y
  unique : ∀ i j f g, lift i f = lift j g → i = j
  fibre : ∀ i f g, lift i f = lift i g ↔
    Related (A:=M.A i) f g ∨ Related (A:=M.A i) f
      (g.comp QuadraticAlgebra.starAlgEquiv.toAlgHom)
  level : Pairs → Level.Values n
  t : s.field
  root : t ^ 2 = algebraMap (ZMod p) s.field ((1 - 4*c δ m : ℤ) : ZMod p)
  specialize : ∀ i f,
    (M.localAction i).tangent (f (2 * QuadraticAlgebra.omega - 1)) = t →
    ∀ j, level (lift i f) j = (M.localAction i).level j (f QuadraticAlgebra.omega)

namespace Fundamental
variable {m : ℕ} (d : Fundamental δ m)

theorem related_iff (A : OrderLattice) (x y : A.Shell (δ.natAbs*m)) :
    Related (A:=A) (d.embedding A x) (d.embedding A y) ↔
    (Quotient.mk'' x : A.ShellOrbit (δ.natAbs*m)) = Quotient.mk'' y := by
  constructor
  · rintro ⟨u,h⟩
    apply Quotient.sound'
    refine ⟨u,(d.embedding A).injective ?_⟩
    apply AlgHom.ext
    intro z
    exact (A.equiv_smul_apply d.pos _ d.eq d.negative u y z).trans (h z).symm
  · intro he
    obtain ⟨u, hu⟩ := Quotient.exact' he
    rw [← hu]
    exact ⟨u, A.equiv_smul_apply d.pos _ d.eq d.negative u y⟩

end Fundamental

namespace Unordered
variable {M : ReductionModel n δ s} {m : ℕ}
    (U : Unordered M m) (d : Fundamental δ m)

def q (o : M.Orbits m) : U.Pairs := U.lift o.1 (d.embedding _ o.2.out)

theorem q_mk (i : M.I) (x : M.Vectors m i) :
    U.q d ⟨i,Quotient.mk'' x⟩ = U.lift i (d.embedding _ x) := by
  apply (U.fibre _ _ _).mpr
  exact .inl ((d.related_iff _ _ _).mpr (Quotient.out_eq' _))

theorem q_onto : Function.Surjective (U.q d) := by
  intro y
  obtain ⟨i,f,rfl⟩ := U.onto y
  obtain ⟨x,rfl⟩ := (d.embedding (M.A i)).surjective f
  exact ⟨_,U.q_mk d i x⟩

theorem q_eq (o o' : M.Orbits m) :
    U.q d o = U.q d o' ↔ o = o' ∨ o = M.opposite o' := by
  rcases o with ⟨i,x⟩
  rcases o' with ⟨j,y⟩
  by_cases he : i = j
  · subst j
    change U.lift i (d.embedding (M.A i) x.out) = U.lift i (d.embedding (M.A i) y.out) ↔ _
    have hneg : (d.embedding (M.A i) y.out).comp QuadraticAlgebra.starAlgEquiv.toAlgHom =
        d.embedding (M.A i) (-y.out) := ((M.A i).equiv_neg d.pos _ d.eq d.negative y.out).symm
    rw [U.fibre, hneg, d.related_iff, d.related_iff, Quotient.out_eq', Quotient.out_eq',
      ← (M.A i).neg_mk, Quotient.out_eq']
    simp only [ReductionModel.opposite, Sigma.mk.injEq, heq_eq_eq, true_and]
  · constructor
    · intro h
      exact False.elim (he (U.unique i j _ _ h))
    · rintro (h|h) <;> exact False.elim (he (congrArg Sigma.fst h))

theorem q_opposite (o : M.Orbits m) : U.q d (M.opposite o) = U.q d o :=
  (U.q_eq d _ _).mpr (.inr rfl)

theorem level_of_positive (o : M.Orbits m) (h : (M.read d o).1 = U.t) :
    U.level (U.q d o) = (M.read d o).2 := by
  apply funext
  apply U.specialize o.1 (d.embedding _ o.2.out)
  rw [Fundamental.embedding, OrderLattice.equiv_apply]
  exact h

theorem level_of_negative (o : M.Orbits m) (h : (M.read d o).1 = -U.t) :
    1 - U.level (U.q d o) = (M.read d o).2 := by
  have ht : (M.read d (M.opposite o)).1 = U.t := by
    rw [M.read_opposite, h, neg_neg]
  have he := U.level_of_positive d (M.opposite o) ht
  rw [U.q_opposite, M.read_opposite] at he
  rw [he]
  exact sub_sub_cancel _ _

end Unordered
#print axioms Unordered.q_onto
#print axioms Unordered.q_eq
#print axioms Unordered.level_of_negative
end PrimeTwists
