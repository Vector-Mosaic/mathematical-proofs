import ECVeluRed

/-!
# Infinite sets of useful specialization points

A prime-to-p isogeny hits every prime-to-p torsion point, already using
prime-to-p torsion in the source. The same remains true after reduction.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

section
variable {K : Type} [Field K] [IsAlgClosed K] {W V : WeierstrassCurve K}
    [W.IsElliptic] [V.IsElliptic]

omit [Fact p.Prime] in
theorem away_onto (e : Isogeny W.toAffine V.toAffine) (hs : Sep e)
    (hc : p.Coprime e.degree) (T : V.toAffine.Point) (ht : Away p T) :
    ∃ P, Away p P ∧ e.toPointHom P = T := by
  obtain ⟨P,hP⟩ := e.toPointHom_surjective T
  refine ⟨P,?_,hP⟩
  obtain ⟨n,hn,he⟩ := ht
  refine ⟨n * e.degree, hn.mul_right hc, ?_⟩
  rw [mul_smul, ← pointMap_dual_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom e,
    hP, ← Hom.pointMap_nsmul, he, Hom.pointMap_zero]

theorem many_nonzero (W : WeierstrassCurve K)
    [W.IsElliptic] (h2 : (2 : K) ≠ 0) (hp : p ≠ 2) :
    Set.Infinite {P : W.toAffine.Point | Away p P ∧ P ≠ 0} := by
  exact (away_infinite W h2 hp).sdiff (Set.finite_singleton _)

omit [IsAlgClosed K] [W.IsElliptic] in
private theorem two_x {I : Type} (T : I → W.toAffine.Point)
    (hn : ∀ i, T i ≠ 0) (hi : (Set.range T).Infinite) :
    ∃ i j, (T i).xCoord ≠ (T j).xCoord := by
  obtain ⟨x, i, rfl⟩ := hi.nonempty
  by_contra! h
  exact hi (((Set.finite_singleton (-(T i))).insert (T i)).subset (by
    rintro _ ⟨j,rfl⟩
    exact Point.eq_or_eq_neg_of_xCoord_eq (hn j) (hn i) (h j i)))

end

namespace Good

variable {M N : Good s}

theorem lift_away (T : M.down) (ht : Away p T) : ∃ P : M.up, Away p P ∧ M.red P = T := by
  obtain ⟨n,hn,he⟩ := ht
  obtain ⟨P,hP,h⟩ := reduce_surjective s (W := M.W) hn T he
  exact ⟨P,⟨n,hn,hP⟩,h⟩

variable (e : M.Iso N)

abbrev Outside := {P : M.up // Away p P ∧ P ∉ e.ker}
abbrev R (i : Outside e) := (residual e).toPointHom (M.red i.val)
abbrev T (i : Outside e) := N.red (e.toPointHom i.val)

theorem T_ne (i : Outside e) : T e i ≠ 0 := by
  have hs := sep_zero e
  intro h
  apply i.property.2
  exact (e.mem_ker_iff_toPointHom_eq_zero i.val).mpr
    (reduce_zero s (W := N.W) (i.property.1.map e.toPointHom) h)

theorem R_ne (hc : p.Coprime e.degree) (i : Outside e) : R e i ≠ 0 := by
  intro h
  apply i.property.2
  apply (mem_residual e hc i.property.1).mp
  have ha := ((residual e).mem_ker_iff_toPointHom_eq_zero (M.red i.val)).mpr h
  rw [residual, ker_veluIsogeny] at ha
  exact ha

theorem T_many (hc : p.Coprime e.degree) : (Set.range (T e)).Infinite := by
  have hs := sep_zero e
  apply (many_nonzero N.bar s.two_ne s.odd).mono
  rintro U ⟨ha,hu⟩
  obtain ⟨Q,hQ,rfl⟩ := lift_away (M := N) U ha
  obtain ⟨P,hP,rfl⟩ := away_onto e hs hc Q hQ
  refine ⟨⟨P,hP,fun hm => hu ?_⟩,rfl⟩
  rw [(e.mem_ker_iff_toPointHom_eq_zero P).mp hm, map_zero]

theorem R_many (hc : p.Coprime e.degree) : (Set.range (R e)).Infinite := by
  have hd : p.Coprime (residual e).degree := by rwa [residual_degree e hc]
  apply (many_nonzero (veluCurve M.bar.toAffine (reducedKernel e)) s.two_ne s.odd).mono
  rintro U ⟨ha,hu⟩
  obtain ⟨Q,hQ,rfl⟩ := away_onto (residual e) (sep_degree _ hd) hd U ha
  obtain ⟨P,hP,rfl⟩ := lift_away (M := M) Q hQ
  refine ⟨⟨P,hP,fun hm => hu ?_⟩,rfl⟩
  apply ((residual e).mem_ker_iff_toPointHom_eq_zero _).mp
  rw [residual, ker_veluIsogeny]
  exact (mem_residual e hc hP).mpr hm

theorem distinct_x (hc : p.Coprime e.degree) :
    (∃ i j : Outside e, (T e i).xCoord ≠ (T e j).xCoord) ∧
    (∃ i j : Outside e, (R e i).xCoord ≠ (R e j).xCoord) :=
  ⟨two_x _ (T_ne e) (T_many e hc), two_x _ (R_ne e hc) (R_many e hc)⟩

end Good

end PrimeTwists.Elliptic.Specialize
