import ECMapExtend

/-!
# Specialization of the endomorphism ring and the tangent character

Multiplication by a scalar integer shifts both differential multipliers by
that integer. This compares tangents even when the reduced map is inseparable.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

namespace Good

variable {M N : Good s}

theorem Agrees.unit (M : Good s) : Agrees (M := M) (N := M) 1 1 := by
  intro P _
  rw [Hom.one_def,Hom.one_def,Hom.id_pointMap, Hom.id_pointMap]

private theorem has_end (hp : 3 < p) (x : Endo M.W) :
    ∃ y : Endo M.bar, Agrees (M := M) (N := M) x y ∧ x.degree = y.degree := by
  apply agrees hp x 1
  rw [Hom.one_def, Hom.degree_id]
  exact Nat.coprime_one_right p

def specializeEnd (M : Good s) (hp : 3 < p) : Endo M.W →+* Endo M.bar where
  toFun x := (has_end (M := M) hp x).choose
  map_one' := (has_end (M := M) hp _).choose_spec.1.unique (Agrees.unit M)
  map_mul' x y := (has_end (M := M) hp _).choose_spec.1.unique
    ((has_end (M := M) hp x).choose_spec.1.comp (has_end (M := M) hp y).choose_spec.1)
  map_zero' := (has_end (M := M) hp _).choose_spec.1.unique (by
    intro P _; rw [Hom.zero_pointMap, Hom.zero_pointMap, map_zero])
  map_add' x y := (has_end (M := M) hp _).choose_spec.1.unique
    ((has_end (M := M) hp x).choose_spec.1.add (has_end (M := M) hp y).choose_spec.1)

theorem end_agrees (M : Good s) (hp : 3 < p) (x : Endo M.W) :
    Agrees (M := M) (N := M) x (M.specializeEnd hp x) :=
  (has_end (M := M) hp x).choose_spec.1

private theorem tangent_prime (M : Good s) (hp : 3 < p) (x : Endo M.W)
    (hc : p.Coprime x.degree) :
    ∃ a : s.v.valuationSubring, (a : Tate.K) = tangent M.W x ∧
      residue _ a = tangent M.bar (M.specializeEnd hp x) := by
  have hx : x ≠ 0 := nonzero_of_coprime (M := M) (N := M) hc
  obtain ⟨e,he⟩ := (Hom.eq_zero_or_exists_ofIsogeny x).resolve_left hx
  subst x
  rw [Hom.degree_ofIsogeny] at hc
  obtain ⟨f,u,_,h,h₁,h₂⟩ := prime_map (M := M) (N := M) e hc
  refine ⟨u,?_,?_⟩
  · exact e.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.unique h₁
      (by simpa only [Hom.pullbackDifferential_ofIsogeny] using tangent_spec M.W (Hom.ofIsogeny e))
  · rw [(M.end_agrees hp _).unique h]
    exact f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.unique h₂
      (by simpa only [Hom.pullbackDifferential_ofIsogeny] using tangent_spec M.bar (Hom.ofIsogeny f))

theorem specialize_tangent (M : Good s) (hp : 3 < p) (x : Endo M.W)
    (a : s.v.valuationSubring) (ha : (a : Tate.K) = tangent M.W x) :
    tangent M.bar (M.specializeEnd hp x) = residue _ a := by
  have hc : p.Coprime (1 : Endo M.W).degree := by
    rw [Hom.one_def, Hom.degree_id]; exact Nat.coprime_one_right p
  obtain ⟨i,_,_,_,_,hi,_⟩ := exists_coprime_shifts hp x 1 hc
  obtain ⟨b,hb,hb'⟩ := tangent_prime M hp _ hi
  have he : b = a + i := by
    apply Subtype.ext
    rw [hb, map_add,map_nsmul,map_one,nsmul_one,← ha]
    change _ = algebraMap s.v.valuationSubring Tate.K (a + i)
    rw [map_add,map_natCast]
    rfl
  rw [he, map_add, map_natCast, map_add, map_nsmul, map_one, map_add, map_nsmul, map_one,
    nsmul_one] at hb'
  exact (add_right_cancel hb').symm

#print axioms specialize_tangent
end Good

end PrimeTwists.Elliptic.Specialize
