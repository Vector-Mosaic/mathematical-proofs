module

public import PrimeTwists.Quadratic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

/-!
# Nontriviality of the genus character

If an absolute Galois character attached to a square root is trivial, the
root descends to the rationals. Thus each nonsquare radicand admits an
automorphism negating its root. Either one of the two automorphisms already
negates both roots, or their product does. This gives a nontrivial action
on the subgroup fixing the product of the roots.
-/

namespace PrimeTwists.QuadraticAction

variable {D d : ℤ}

/-- The fixed field of the absolute Galois group is ℚ. A rational square
root of an integer implies that the integer is a square. -/
theorem exists_neg_of_not_isSquare (qd : QuadraticAction d) (hd : ¬ IsSquare d) :
    ∃ g : GQ, qd.χ g = -1 := by
  by_contra h
  have hfix (g : GQ) : g qd.root = qd.root :=
    (qd.fix_iff g).2 ((Int.units_eq_one_or (qd.χ g)).resolve_right (fun he => h ⟨g, he⟩))
  obtain ⟨r, hr⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) qd.root).2 hfix
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨r, ?_⟩
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [map_intCast, map_mul, hr, ← sq, qd.square]

theorem exists_neg (qd : QuadraticAction d) (hd : Squarefree d.natAbs)
    (hd1 : 1 < d.natAbs) : ∃ g : GQ, qd.χ g = -1 := by
  apply qd.exists_neg_of_not_isSquare
  rintro ⟨n, rfl⟩
  rw [Int.natAbs_mul] at hd hd1
  have hn : n.natAbs = 1 := Nat.isUnit_iff.mp (hd n.natAbs dvd_rfl)
  simp [hn] at hd1

variable (qD : QuadraticAction D) (qd : QuadraticAction d)
  (hD : Squarefree D.natAbs) (hd : Squarefree d.natAbs)
  (hD1 : 1 < D.natAbs) (hd1 : 1 < d.natAbs)

include hD hd hD1 hd1

/-- The two square roots can be negated simultaneously. This needs no
independence assumption on the two quadratic extensions. -/
theorem exists_both_neg : ∃ g : GQ, qD.χ g = -1 ∧ qd.χ g = -1 := by
  obtain ⟨g, hg⟩ := qD.exists_neg hD hD1
  obtain ⟨s, hs⟩ := qd.exists_neg hd hd1
  rcases Int.units_eq_one_or (qd.χ g) with hg' | hg'
  · rcases Int.units_eq_one_or (qD.χ s) with hs' | hs'
    · exact ⟨g * s, by rw [map_mul, hg, hs', mul_one], by rw [map_mul, hg', hs, one_mul]⟩
    · exact ⟨s, hs', hs⟩
  · exact ⟨g, hg, hg'⟩

/-- The restriction to the subgroup fixing the product of the two roots
takes both values in the sign group. -/
theorem genus_surjective :
    Function.Surjective (qD.χ.comp (qD.mul qd).χ.ker.subtype) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  obtain ⟨g, hg, hg'⟩ := qD.exists_both_neg qd hD hd hD1 hd1
  have hker : g ∈ (qD.mul qd).χ.ker := by
    rw [MonoidHom.mem_ker, mul_χ, MonoidHom.mul_apply, hg, hg']
    simp
  exact ⟨⟨g, hker⟩, hg⟩

#print axioms exists_neg_of_not_isSquare
#print axioms exists_neg
#print axioms exists_both_neg
#print axioms genus_surjective

end PrimeTwists.QuadraticAction
