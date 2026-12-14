import ECTwice
import ECIndex
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Finiteness of supersingular pairs

The square of Frobenius fixes the invariant of every curve in our
index. For a fixed invariant, carry the generators to a common curve.
Two equal images give equivalent pairs, and the torsion of the common
curve is finite for every nonzero level.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Isogeny WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F] {n p : ℕ}

/-- A degree-one isogeny is a change of variables. -/
private theorem invariant {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]
    (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) : W.j = V.j := by
  obtain ⟨C, h, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one e he
  change C • W = V at h
  subst V
  exact (variableChange_j W C).symm

theorem Pair.j_fixed [Fact p.Prime] [CharP F p] (A : Pair F n) :
    A.W.j ^ (p * p) = A.W.j := by
  obtain ⟨e, he, -⟩ := twice (p := p) A.W A.ss
  have h := invariant (W := (A.W.map (frobenius F p)).map (frobenius F p)) (V := A.W) e he
  rw [map_j, map_j, frobenius_def, frobenius_def, ← pow_mul] at h
  exact h

/-- Move all generators in one fibre into the torsion of one curve. -/
private theorem finite_fibre [IsAlgClosed F] [NeZero n] {I : Type} (A : I → Pair F n)
    (V : WeierstrassCurve F) [V.IsElliptic] (hj : ∀ i, (A i).W.j = V.j)
    (hi : ∀ i j (e : Isogeny (A i).W.toAffine (A j).W.toAffine), e.degree = 1 →
      (Hom.ofIsogeny e).pointMap (A i).T = (A j).T → i = j) : Finite I := by
  choose C hC using fun i => exists_variableChange_of_j_eq (A i).W V (hj i)
  let e (i : I) : Isogeny (A i).W.toAffine V.toAffine := variableChangeIsogeny (C i) (hC i)
  have he (i : I) : (e i).degree = 1 := degree_variableChangeIsogeny _ _
  let T (i : I) : Tor V n := ⟨(Hom.ofIsogeny (e i)).pointMap (A i).T, by
    change (n : ℤ) • (Hom.ofIsogeny (e i)).pointMap (A i).T = 0
    have ht := addOrderOf_nsmul_eq_zero (A i).T
    rw [(A i).ht] at ht
    rw [natCast_zsmul, ← Hom.pointMap_nsmul, ht, Hom.pointMap_zero]⟩
  have : Finite (Tor V n) := V.finite_torsionBy (Int.natCast_ne_zero.mpr (NeZero.ne n))
  refine Finite.of_injective T fun i j hij => ?_
  have h := congrArg (fun z : Tor V n => z.val) hij
  change (Hom.ofIsogeny (e i)).pointMap (A i).T = (Hom.ofIsogeny (e j)).pointMap (A j).T at h
  refine hi i j ((e j).dual.comp (e i)) ?_ ?_
  · rw [degree_comp, degree_dual, he, he, one_mul]
  · rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, h, pointMap_dual_pointMap,
      he, one_smul]

/-- There are finitely many geometric supersingular pairs of any positive level. -/
theorem finite_index [IsAlgClosed F] [hp : Fact p.Prime] [CharP F p] [NeZero n] :
    Finite (Index F n) := by
  let j : Index F n → F := fun i => (representative i).W.j
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_finite_fibers j
  · have hp2 : 1 < p * p := by
      simpa only [sq] using one_lt_pow₀ hp.out.one_lt (by decide : 2 ≠ 0)
    apply (Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_X_ne_zero (R := F) hp2)).subset
    rintro _ ⟨i, -, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact (representative i).j_fixed
  · rintro _ ⟨i, -, rfl⟩
    rw [Set.univ_inter]
    apply Set.finite_coe_iff.mp
    apply finite_fibre (fun x => representative x.val) (representative i).W
    · exact fun x => x.property
    · intro x y e he ht
      apply Subtype.ext
      exact rep_eq ⟨e, he, 1, by rw [one_smul]; exact ht⟩

#print axioms finite_index

end PrimeTwists.Elliptic
