import ECVeluChange

/-!
# Reduction of a prime-to-p isogeny

The normalization of the actual isogeny reduces to a change of variables
on the quotient of the special fibre. This controls both the image on
torsion and the exact pullback of the invariant differential.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

namespace Good

variable {M N : Good s}

def Agrees (f : M.Map N) (g : M.Small N) : Prop :=
  ∀ P : M.up, Away p P → g.pointMap (M.red P) = N.red (f.pointMap P)

theorem prime_map (e : M.Iso N) (hc : p.Coprime e.degree) :
    ∃ (f : M.SmallIso N) (u : s.v.valuationSubring),
      f.degree = e.degree ∧ Agrees (Hom.ofIsogeny e) (Hom.ofIsogeny f) ∧
      e.pullbackDifferential N.W.toAffine.invariantDifferential =
        (u : Tate.K) • M.W.toAffine.invariantDifferential ∧
      f.pullbackDifferential N.bar.toAffine.invariantDifferential =
        residue _ u • M.bar.toAffine.invariantDifferential := by
  obtain ⟨D,he,hD⟩ := integral_change e hc
  let C := D.map (residue _)
  have heq : C • veluCurve M.bar.toAffine (reducedKernel e) = N.bar := by
    refine change_of_many C ((T_many e hc).mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨T_ne e i,R e i,R_ne e hc i,hD i⟩
  let g := variableChangeIsogeny C heq
  have hg : g.degree = 1 := degree_variableChangeIsogeny C heq
  have hgs : Sep g := sep_degree (p := p) _ (by rw [hg]; exact Nat.coprime_one_right p)
  have hs := sep_zero e
  refine ⟨g.comp (residual e), D.u, by rw [degree_comp,hg,one_mul,residual_degree e hc],
    ?_,he,?_⟩
  · intro P hP
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      Hom.pointMap_ofIsogeny_eq_toPointHom (residual e), Hom.pointMap_ofIsogeny_eq_toPointHom e]
    by_cases hm : P ∈ e.ker
    · have hz : (residual e).toPointHom (M.red P) = 0 := by
        apply ((residual e).mem_ker_iff_toPointHom_eq_zero _).mp
        rw [residual, ker_veluIsogeny]
        exact (mem_residual e hc hP).mpr hm
      rw [hz, Hom.pointMap_zero, (e.mem_ker_iff_toPointHom_eq_zero P).mp hm, map_zero]
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom g]
    let i : Outside e := ⟨P,hP,hm⟩
    exact (changed_iff C heq _ (R_ne e hc i) _ (T_ne e i)).mp (hD i)
  · unfold g residual
    rw [pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential, map_smul,
      velu_pullback s.two_ne]
    rfl

#print axioms prime_map
end Good

end PrimeTwists.Elliptic.Specialize
