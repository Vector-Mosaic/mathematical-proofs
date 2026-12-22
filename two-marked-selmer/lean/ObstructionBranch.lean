import ObstructionChord
import GlueGalois
import OrbitChange

/-! # Identifying the cocycle by the image of the first branch point -/

noncomputable section
open TwoMarked.Orbit (Mat G G' project transform factor B0 CQ weier curve inclusion)
open WeierstrassCurve.Affine
open scoped Classical
namespace TwoMarked.Obstruction.Transport
variable {K : Type} [Field K]

theorem bottom_row {u D T w E P d e : K} {A : Orbit.Small K}
    (h : (d • shift u D T) * A = e • shift w E P) :
    d*D*A 1 0 = e*(T-P) ∧ d*D*A 1 1 = e*((T-P)*w+E) := by
  have he (i j) := congrArg (fun m : Orbit.Small K => m i j) h
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,shift,
    Fin.sum_univ_two] at he
  constructor
  · have h₀ := he 0 0
    have h₁ := he 1 0
    simp at h₀ h₁
    linear_combination T*h₀+h₁
  · have h₀ := he 0 1
    have h₁ := he 1 1
    simp at h₀ h₁
    linear_combination T*h₀+h₁

variable {a b r s u A t v w C : K}

lemma torsion_ordinate {p : (weier a b r s).toAffine.Nonsingular t v}
    (ht : Point.some t v p + Point.some t v p = 0) : 2*v+a*t+b = 0 := by
  rw [← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq] at ht
  have h := ht.2
  dsimp [negY,weier,WeierstrassCurve.toAffine] at h
  linear_combination h

lemma ratio_zero [CharZero K] [IsAlgClosed K]
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    (g : G' K) (hf : project g • B0 a b r s = B0 a b r s)
    (hz : g.val 0 1 0 = 0) : project g = 1 := by
  obtain ⟨T,ht,he⟩ := (Orbit.inclusion_stabilizer hd hr _).mp hf
  rcases T with _|⟨t,v,q⟩
  · exact he.symm.trans (Orbit.inclusion_zero _ _ _ _ ht)
  obtain ⟨f,hf,hn,-⟩ := (Orbit.inclusion_some q ht).infinity
  obtain ⟨d,_,hd⟩ := (Orbit.project_eq _ _).mp (hf.trans he)
  exact False.elim (hn (by rw [hd,Matrix.smul_apply,hz,smul_zero]))

theorem cocycle_test [CharZero K] [IsAlgClosed K]
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    {p : (weier a b r s).toAffine.Nonsingular u A}
    {q : (weier a b r s).toAffine.Nonsingular w C}
    (hD : 2*A+a*u+b ≠ 0) (hE : 2*C+a*w+b ≠ 0)
    (g : G' K) (hf : project g • B0 a b r s = B0 a b r s)
    {d e : K} (hd' : d ≠ 0) (he' : e ≠ 0)
    (h : (d • shift u (2*A+a*u+b) (tangent a b r s u A+a)) * g.val 0 =
      e • shift w (2*C+a*w+b) (tangent a b r s w C+a))
    {T : (weier a b r s).toAffine.Point} (ht : T+T=0)
    (ht' : Point.some u A p + T = Point.some w C q) :
    project g = inclusion T ht := by
  obtain ⟨h₀,h₁⟩ := bottom_row h
  rcases T with _|⟨t,v,hv⟩
  · change Point.some u A p + 0 = _ at ht'
    rw [add_zero,Point.some.injEq] at ht'
    obtain ⟨rfl,rfl⟩ := ht'
    refine Eq.trans ?_ (Orbit.inclusion_zero a b r s ht).symm
    apply ratio_zero hd hr g hf
    exact (mul_eq_zero.mp (h₀.trans (by ring))).resolve_left (mul_ne_zero hd' hD)
  obtain ⟨hne,he⟩ := detect_slope hD hE (torsion_ordinate ht) ht'
  apply Orbit.inclusion_detect hd hr hv ht hf
  refine ⟨g,rfl,?_,?_⟩
  · exact right_ne_zero_of_mul (h₀.trans_ne (mul_ne_zero he' hne))
  · apply mul_left_cancel₀ (mul_ne_zero hd' hD)
    rw [h₁,he,mul_left_comm,mul_left_comm (d * _),h₀]

end TwoMarked.Obstruction.Transport
