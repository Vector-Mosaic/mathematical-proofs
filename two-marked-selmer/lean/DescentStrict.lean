import DescentLocal

/-!
# Strict classes and the factor of four

Two independent local Kummer images exhaust a local quotient of order at
most four. Their global representatives therefore give a transversal of
the strict kernel. The three nonzero marked classes lie outside it.
-/

noncomputable section
open scoped Classical WeierstrassCurve
open WeierstrassCurve

namespace TwoMarked.Selmer.Descent

section Four
variable {B : Type} [AddCommGroup B]

def four (a b : B) : Fin 4 → B := ![0,a,b,a+b]

theorem four_inj (a b : B) (ha : a ≠ 0) (hb : b ≠ 0) (hd : a ≠ b)
    (hs : a+b ≠ 0) : Function.Injective (four a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [four,ha,hb,hd,hs,Ne.symm ha,Ne.symm hb,Ne.symm hd,Ne.symm hs]

theorem four_bij [Finite B] (a b : B) (hcard : Nat.card B ≤ 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : a ≠ b) (hs : a+b ≠ 0) :
    Function.Bijective (four a b) ∧ Nat.card B = 4 := by
  have hi := four_inj a b ha hb hd hs
  have he : Nat.card (Fin 4) = Nat.card B := le_antisymm (Nat.card_le_card_of_injective _ hi)
    (by simpa using hcard)
  exact ⟨(Nat.bijective_iff_injective_and_card _).2 ⟨hi,he⟩,by simpa using he.symm⟩

theorem four_map {A : Type} [AddCommGroup A] (f : A →+ B) (a b : A) (i : Fin 4) :
    f (four a b i) = four (f a) (f b) i := by
  fin_cases i <;> simp [four]

theorem bijective_surj {A : Type} [AddCommGroup A] (f : A →+ B) {a b : A}
    (h : Function.Bijective (four (f a) (f b))) : Function.Surjective f := by
  intro c
  obtain ⟨i,rfl⟩ := h.2 c
  exact ⟨four a b i,four_map f a b i⟩

end Four

variable {x : Label} {F : Type} [Field F] [CharZero F]
    (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F)

def strict : AddSubgroup (Sel₂ x) := (localize F hΔ hv).ker

def markedClass (P : Rational x) : Sel₂ x := kummer hΔ (mk2 P)

def Independent (F : Type) [Field F] [CharZero F] (P Q : Rational x) : Prop :=
  let a := (curve x).toAffine.pointMap F P
  let b := (curve x).toAffine.pointMap F Q
  (¬ ∃ R, R+R=a) ∧ (¬ ∃ R, R+R=b) ∧ (¬ ∃ R, R+R=a-b)

theorem distinct_images (P Q : Rational x) (hi : Independent F P Q) :
    let f := localize F hΔ hv
    let a := f (markedClass hΔ P)
    let b := f (markedClass hΔ Q)
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a+b ≠ 0 := by
  let f := localize F hΔ hv
  let a := f (markedClass hΔ P)
  let b := f (markedClass hΔ Q)
  have ha : a ≠ 0 := mt (localize_kummer_zero_iff F hΔ hv P).mp hi.1
  have hb : b ≠ 0 := mt (localize_kummer_zero_iff F hΔ hv Q).mp hi.2.1
  have hd : a ≠ b := by
    intro he
    apply hi.2.2
    rw [← mk2_zero,map_sub,sub_eq_zero,← localize_kummer F hΔ hv,← localize_kummer F hΔ hv]
    exact he
  refine ⟨ha,hb,hd,?_⟩
  intro he
  have hb' : b+b = 0 := by
    unfold b
    rw [← map_add,killed_by_two,map_zero]
  exact hd (add_right_cancel (he.trans hb'.symm))

theorem avoid_strict (P Q : Rational x) (hi : Independent F P Q) :
    markedClass hΔ P ∉ strict hΔ hv ∧ markedClass hΔ Q ∉ strict hΔ hv ∧
    markedClass hΔ (- (P+Q)) ∉ strict hΔ hv := by
  obtain ⟨ha,hb,_,hs⟩ := distinct_images hΔ hv P Q hi
  refine ⟨ha,hb,?_⟩
  rw [strict,AddMonoidHom.mem_ker,markedClass,map_neg,map_add,map_neg,map_add,map_neg,map_add,
    neg_eq_zero]
  exact hs

theorem marks_bij [Finite (Mod2 (Local F x))] (hc : Nat.card (Mod2 (Local F x)) ≤ 4)
    (P Q : Rational x) (hi : Independent F P Q) :
    let f := localize F hΔ hv
    Function.Bijective (four (f (markedClass hΔ P)) (f (markedClass hΔ Q))) ∧
    Nat.card (Mod2 (Local F x)) = 4 := by
  obtain ⟨ha,hb,hd,hs⟩ := distinct_images hΔ hv P Q hi
  exact four_bij _ _ hc ha hb hd hs

theorem strict_order [Finite (Mod2 (Local F x))] (hc : Nat.card (Mod2 (Local F x)) ≤ 4)
    (P Q : Rational x) (hi : Independent F P Q) :
    let k := Nat.card (strict hΔ hv)
    Function.Surjective (localize F hΔ hv) ∧ 0 < k ∧ order x = 4*k ∧
      16 + order x = 20 + 4*(k-1) := by
  let : Finite (Sel₂ x) := finite hΔ
  obtain ⟨hb,hc'⟩ := marks_bij hΔ hv hc P Q hi
  have hs := bijective_surj (A := Sel₂ x) (B := Mod2 (Local F x))
    (a := markedClass hΔ P) (b := markedClass hΔ Q) (localize F hΔ hv) hb
  have hk : 0 < Nat.card (strict hΔ hv) := Nat.card_pos
  have he : order x = 4 * Nat.card (strict hΔ hv) := by
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective _ hs
    rw [order,strict,AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (localize F hΔ hv).ker,Nat.card_congr heq.toEquiv,hc']
  exact ⟨hs,hk,he,by omega⟩

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.avoid_strict
#print axioms TwoMarked.Selmer.Descent.strict_order
