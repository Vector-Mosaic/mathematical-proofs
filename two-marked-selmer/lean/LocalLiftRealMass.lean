import LocalLiftRealDouble

/-! Count real point classes modulo doubles and rational two-torsion
on an arbitrary real elliptic Weierstrass model. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift.RealPlace
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Mod2 (W : WeierstrassCurve ℝ) :=
  W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range

abbrev Torsion (W : WeierstrassCurve ℝ) :=
  {P : W.toAffine.Point // P + P = 0}

variable {W : WeierstrassCurve ℝ} {R L U : ℝ}

lemma class_zero (P : W.toAffine.Point) : (P : Mod2 W) = 0 ↔ IsDouble P := by
  rw [QuotientAddGroup.eq_zero_iff]
  simp only [AddMonoidHom.mem_range,nsmulAddMonoidHom_apply,two_nsmul,IsDouble]

lemma class_eq (P Q : W.toAffine.Point) : (P : Mod2 W) = Q ↔ IsDouble (-P+Q) := by
  rw [QuotientAddGroup.eq]
  simp only [AddMonoidHom.mem_range,nsmulAddMonoidHom_apply,two_nsmul,IsDouble]

variable [W.IsElliptic]

def branch {x : ℝ} (hx : g W x = 0) : W.toAffine.Point :=
  Point.some x _ (affine_point (W:=W) (x:=x) (V:=0) (by rw [hx];norm_num))

lemma branch_ne_zero {x : ℝ} (hx : g W x = 0) : branch hx ≠ 0 :=
  Point.some_ne_zero _

lemma branch_ne {x y : ℝ} {hx : g W x = 0} {hy : g W y = 0} (hxy : x ≠ y) :
    branch hx ≠ branch hy := by
  simp only [branch,Point.some.injEq,ne_eq]
  exact fun h => hxy h.1

lemma branch_torsion {x : ℝ} (hx : g W x = 0) : branch hx + branch hx = 0 := by
  apply Point.add_of_Y_eq rfl
  unfold ordinate negY
  ring

lemma torsion_cases {P : W.toAffine.Point} (h : P + P = 0) :
    P = 0 ∨ ∃ x : ℝ, ∃ hx : g W x = 0, P = branch hx := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y P =>
    have he := eq_neg_iff_add_eq_zero.mpr h
    rw [Point.neg_some,Point.some.injEq] at he
    have hn := he.2
    unfold negY at hn
    have hx : g W x = 0 := by
      rw [g,← (complete W x y).mp P.1,show 2*y+W.a₁*x+W.a₃=0 by linear_combination hn]
      norm_num
    exact Or.inr ⟨x,hx,mk_equal W.toAffine _ _ rfl (by unfold ordinate; linear_combination hn/2)⟩

lemma TopRoot.one_component (h : TopRoot W R) (hlow : ∀ x, x < R → g W x < 0) :
    Nat.card (Mod2 W) = 1 ∧ Nat.card (Torsion W) = 2 := by
  have heq : (Set.univ : Set (Mod2 W)) = {0} := by
    ext C
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective C
    simp only [Set.mem_univ,Set.mem_singleton_iff,true_iff]
    rw [class_zero,h.double_iff]
    cases P with
    | zero => trivial
    | some x y hP =>
      change R ≤ x
      by_contra! hlt
      have hy := (complete W x y).mp hP.1
      exact (hlow x hlt).not_ge ((sq_nonneg _).trans_eq hy)
  have ht : {P : W.toAffine.Point | P+P=0} = {branch h.root,0} := by
    ext P
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro hP
      rcases torsion_cases hP with h0 | ⟨x,hx,rfl⟩
      · exact Or.inr h0
      have he : x = R := le_antisymm (h.last x hx) (le_of_not_gt (fun hl => (hlow x hl).ne hx))
      subst x
      exact Or.inl rfl
    · rintro (rfl|rfl)
      · exact branch_torsion _
      · exact zero_add _
  constructor
  · rw [← Set.ncard_univ,heq,Set.ncard_singleton]
  · change Nat.card ↥({P : W.toAffine.Point | P+P=0}) = 2
    rw [Nat.card_coe_set_eq,ht,Set.ncard_pair (branch_ne_zero _)]

lemma TopRoot.two_components (h : TopRoot W R) (hLU : L < U) (hUR : U < R)
    (hfac : ∀ x, g W x = 4*(x-L)*(x-U)*(x-R)) :
    Nat.card (Mod2 W) = 2 ∧ Nat.card (Torsion W) = 4 := by
  have hL : g W L = 0 := by rw [hfac];ring
  have hU : g W U = 0 := by rw [hfac];ring
  have hn : ¬Outer W R (branch hL) := (hLU.trans hUR).not_ge
  have hc : (branch hL : Mod2 W) ≠ 0 := mt ((class_zero _).trans (h.double_iff _)).mp hn
  have heq : (Set.univ : Set (Mod2 W)) = {↑(branch hL),0} := by
    ext C
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective C
    simp only [Set.mem_univ,Set.mem_insert_iff,Set.mem_singleton_iff,true_iff]
    by_cases hP : Outer W R P
    · exact Or.inr ((class_zero _).mpr ((h.double_iff _).mpr hP))
    · exact Or.inl ((class_eq _ _).mpr (h.same_lower hP hn))
  constructor
  · rw [← Set.ncard_univ,heq,Set.ncard_pair hc]
  change Nat.card ↥({P : W.toAffine.Point | P+P=0}) = 4
  rw [Nat.card_coe_set_eq,Set.ncard_eq_four]
  refine ⟨branch hL,branch hU,branch h.root,0,branch_ne hLU.ne,branch_ne (hLU.trans hUR).ne,
    branch_ne_zero _,branch_ne hUR.ne,branch_ne_zero _,branch_ne_zero _,?_⟩
  ext P
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hP
    rcases torsion_cases hP with h0 | ⟨x,hx,rfl⟩
    · exact Or.inr (Or.inr (Or.inr h0))
    have hcases : x=L ∨ x=U ∨ x=R := by
      simpa [hfac,mul_eq_zero,sub_eq_zero,or_assoc] using hx
    rcases hcases with rfl | rfl | rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact branch_torsion _
    · exact branch_torsion _
    · exact branch_torsion _
    · exact zero_add _

theorem real_counts (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    (Nat.card (Mod2 W) = 1 ∧ Nat.card (Torsion W) = 2) ∨
    (Nat.card (Mod2 W) = 2 ∧ Nat.card (Torsion W) = 4) := by
  obtain ⟨R,hR,hmax⟩ := max_root W
  obtain ⟨h,h'|⟨L,U,hLU,hUR,hfac⟩⟩ := classify hR hmax
  · exact Or.inl (h.one_component h')
  · exact Or.inr (h.two_components hLU hUR hfac)

theorem real_mass (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    Finite (Mod2 W) ∧ Finite (Torsion W) ∧
    (Nat.card (Mod2 W) : ℝ) / Nat.card (Torsion W) = 1/2 := by
  rcases real_counts W with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    exact ⟨Nat.finite_of_card_ne_zero (by rw [h₁]; decide),
      Nat.finite_of_card_ne_zero (by rw [h₂]; decide),by rw [h₁,h₂];norm_num⟩

end TwoMarked.LocalLift.RealPlace

#print axioms TwoMarked.LocalLift.RealPlace.real_mass
