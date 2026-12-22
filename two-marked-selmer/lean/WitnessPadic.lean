import WitnessIndex
import WitnessQuartic
import OrbitGeometric
import DescentStrict

/-! The split residue test forces four classes uniformly on the whole p-adic fibre.
The three marked points represent the three nonzero classes. -/

noncomputable section
open WeierstrassCurve
open scoped Classical
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

def padicResidue (a b r s : ℤ_[p]) : Residue p :=
  (PadicInt.toZMod a, PadicInt.toZMod b, PadicInt.toZMod r, PadicInt.toZMod s)

def padicModel (a b r s : ℤ_[p]) : WeierstrassCurve ℤ_[p] :=
  let h := -r-s
  ⟨a,0,b,r*s+r*h+s*h,-(r*s*h)⟩

lemma padic_coe (a b r s : ℤ_[p]) :
    (padicModel a b r s).map (algebraMap ℤ_[p] ℚ_[p]) = Orbit.weier (a : ℚ_[p]) b r s := by
  ext <;> simp [padicModel,Orbit.weier]

lemma padic_red (a b r s : ℤ_[p]) :
    (padicModel a b r s).map PadicInt.toZMod = reducedModel (padicResidue a b r s) := by
  ext <;> simp [padicModel,padicResidue,reducedModel]

theorem padic_delta (hp : 101 ≤ p) {a b r s : ℤ_[p]} (hx : padicResidue a b r s ∈ splitGood p) :
    (Orbit.weier (a : ℚ_[p]) b r s).Δ ≠ 0 := by
  have h₁₆ : (-16 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero,show (16:ZMod p) = 2^4 by ring]
    exact pow_ne_zero _ (nonzero_two hp)
  rw [← padic_coe,map_Δ]
  intro h
  have h₀ := (IsFractionRing.injective ℤ_[p] ℚ_[p]) (h.trans (map_zero _).symm)
  have hn := congrArg (PadicInt.toZMod (p := p)) h₀
  rw [← map_Δ,padic_red,discr_model hp,map_zero] at hn
  exact mul_ne_zero h₁₆ (simple_discr hp (stratum_test (Or.inl hx))) hn

lemma padic_mark (hp : 101 ≤ p) {a b r s : ℤ_[p]} (hx : padicResidue a b r s ∈ splitGood p)
    {t : ℤ_[p]} (ht : t = r ∨ t = s ∨ t = -r-s) :
    (Orbit.weier (a : ℚ_[p]) b r s).toAffine.Nonsingular (t : ℚ_[p]) 0 := by
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero (padic_delta hp hx),Affine.equation_iff]
  rcases ht with rfl | rfl | rfl <;> simp [Orbit.weier] <;> ring

lemma padic_notDouble (hp : 101 ≤ p) {a b r s : ℤ_[p]} (hx : padicResidue a b r s ∈ splitGood p)
    {t : ℤ_[p]} (ht : t = r ∨ t = s ∨ t = -r-s) :
    ¬ ∃ R, R+R = Affine.Point.some _ _ (padic_mark hp hx ht) := by
  intro h
  obtain ⟨m,hm⟩ := tangent_of_double rfl (padic_mark hp hx ht) h
  have he : quartic (a : ℚ_[p]) b (padicModel a b r s).a₄ t m = 0 := by
    simpa [padicModel,Orbit.weier] using hm
  obtain ⟨z,hz⟩ := reduce_tangent_local m he
  have ht' : PadicInt.toZMod t = PadicInt.toZMod r ∨ PadicInt.toZMod t = PadicInt.toZMod s ∨
      PadicInt.toZMod t = -PadicInt.toZMod r - PadicInt.toZMod s := by
    rcases ht with rfl | rfl | rfl <;> simp
  apply noQuartic_mod hp hx ht' z
  simpa [padicResidue,padicModel,reducedModel] using hz

lemma four_marks {G : Type} [AddCommGroup G] {P Q T : G}
    (e : P+Q = -T) (hP : ¬ ∃ R, R+R=P) (hQ : ¬ ∃ R, R+R=Q) (hT : ¬ ∃ R, R+R=T)
    (hf : Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range))
    (hc : Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) ≤ 4) :
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 4 := by
  let D := (nsmulAddMonoidHom (α := G) 2).range
  have hn (x : G) : (x : G ⧸ D) ≠ 0 ↔ ¬ ∃ R, R+R=x := by
    rw [ne_eq,QuotientAddGroup.eq_zero_iff]
    simp only [D,AddMonoidHom.mem_range,nsmulAddMonoidHom_apply,two_nsmul]
  have hs : (P : G ⧸ D) + Q ≠ 0 := by
    rw [← QuotientAddGroup.mk_add,e,QuotientAddGroup.mk_neg,neg_ne_zero]
    exact (hn T).mpr hT
  have hd : (P : G ⧸ D) ≠ Q := by
    intro he
    rw [he] at hs
    apply hs
    rw [← QuotientAddGroup.mk_add,QuotientAddGroup.eq_zero_iff]
    exact ⟨Q,two_nsmul Q⟩
  exact (Selmer.Descent.four_bij _ _ hc ((hn P).mpr hP) ((hn Q).mpr hQ) hd hs).2

theorem padic_four (hp : 101 ≤ p) {a b r s : ℤ_[p]} (hx : padicResidue a b r s ∈ splitGood p) :
    let W := Orbit.weier (a : ℚ_[p]) b r s
    let G := W.toAffine.Point
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 4 := by
  let W := Orbit.weier (a : ℚ_[p]) b r s
  have : W.IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]
    exact padic_delta hp hx
  obtain ⟨hf,_,he⟩ := local_formula p W
  rw [ite_eq_right (by omega : p ≠ 2), mul_one] at he
  have hn : (r : ℚ_[p]) ≠ s := by
    intro e
    apply distinct_marks (Or.inl hx)
    exact congrArg PadicInt.toZMod (IsFractionRing.injective ℤ_[p] ℚ_[p] e)
  refine four_marks ?_ (padic_notDouble hp hx (Or.inl rfl))
    (padic_notDouble hp hx (Or.inr (Or.inl rfl)))
    (padic_notDouble hp hx (Or.inr (Or.inr rfl))) hf (he.trans_le (two_torsion_bound W))
  rw [Affine.Point.add_of_X_ne' hn,neg_inj,Affine.Point.some.injEq,Affine.slope_of_X_ne hn]
  simp [Affine.negAddY,Affine.addX,Orbit.weier]

#print axioms padic_four
end TwoMarked.Witness
