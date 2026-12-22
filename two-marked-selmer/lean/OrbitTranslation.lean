import OrbitChord

/-! The geometric stabilizer acts on the cover by the corresponding
translations, with their signs fixed by the determinant normalization. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit.Cover

variable {K : Type} [Field K] {a b r s u v : K}

theorem same_abscissa {y : K} (h : (weier a b r s).toAffine.Nonsingular u y)
    (h' : (weier a b r s).toAffine.Nonsingular u v) (ht : 2*v+a*u+b=0) : y = v := by
  have he := (equation_iff_curve ..).mp h.1
  have he' := (equation_iff_curve ..).mp h'.1
  unfold curve at he he'
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination he - he' - (y-v)*ht

theorem translated (h : (weier a b r s).toAffine.Nonsingular u v)
    (ht : 2*v+a*u+b=0) (ht' : Point.some u v h + Point.some u v h = 0)
    (P : (weier a b r s).toAffine.Point) :
    equiv (pull (xMatrix u (derivAt a r s u v)) (encode P))
      (encode (P + Point.some u v h)) := by
  rcases P with _|⟨x,y,hxy⟩
  · change equiv (pull _ (encode (0 : (weier a b r s).toAffine.Point)))
      (encode (0 + Point.some u v h))
    rw [zero_add]
    refine ⟨1,one_ne_zero,?_⟩
    rw [scale_one]
    apply raw_ext
    · funext i
      fin_cases i <;> simp [pull,encode,xMatrix]
    simp [pull,encode,ht]
  by_cases hx : x = u
  · subst x
    have hy := same_abscissa hxy h ht
    subst y
    have hc : derivAt a r s u v ≠ 0 := by
      have hn := ((WeierstrassCurve.Affine.nonsingular_iff' _ _).mp h).2
      dsimp [weier,WeierstrassCurve.toAffine] at hn
      intro he
      apply hn.resolve_right (not_not.mpr ht)
      unfold derivAt at he
      linear_combination -he
    rw [ht']
    refine ⟨_,hc,raw_ext ?_ ?_⟩
    · funext i
      fin_cases i <;> simp [pull,encode,xMatrix,scale]
      ring
    simp [pull,encode,ht,scale]
  exact translated_coord hx hxy h ht

theorem pull_inclusion (T : (weier a b r s).toAffine.Point)
    (ht : T+T=0) (f : G' K) (hf : project f = inclusion T ht)
    (P : (weier a b r s).toAffine.Point) :
    equiv (pull (f.val 0) (encode P)) (encode (P + T)) := by
  rcases inclusion_realizes T ht with ⟨hT,hi⟩|⟨x,y,hxy,rfl,he,g,hg,_,t,hn,hx⟩
  · rw [hT,add_zero]
    have hh : project f = project 1 := (hf.trans hi).trans (map_one project).symm
    simpa only [G'.val_one,Pi.one_apply,pull_one] using pull_project hh (encode P)
  apply (pull_project (hf.trans hg.symm) _).trans
  rw [hx,pull_smul]
  exact equiv.trans ⟨_,hn,rfl⟩ (translated hxy he ht P)

end TwoMarked.Orbit.Cover
