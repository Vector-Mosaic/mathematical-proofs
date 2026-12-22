import WitnessCount

/-! Rational points of the short model and ordered pairs with distinct nonzero
    classes in the quotient by doubling. -/

noncomputable section
open Finset WeierstrassCurve
open scoped Classical
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

def short (c : Pair p) : Affine (ZMod p) := ⟨0,0,0,c.1,c.2⟩
abbrev E (c : Pair p) := (short c).Point
instance pointsFintype (c : Pair p) : Fintype (E c) :=
  Fintype.ofEquiv (Option {xy : Pair p // (short c).Nonsingular xy.1 xy.2})
    (Affine.nonsingularPointEquiv (short c)).symm

lemma nonzero_two (hp : 101 ≤ p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma nonzero_three (hp : 101 ≤ p) : (3 : ZMod p) ≠ 0 := by
  change ((3 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma smooth (hp : 101 ≤ p) {c : Pair p}
    (hc : (roots c).card = 3 ∨ (roots c).card = 0) (x y : ZMod p) :
    (short c).Nonsingular x y ↔ y^2 = cubic c x := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [short, cubic, zero_mul, mul_zero, add_zero, zero_sub,
    ne_eq, neg_eq_zero]
  refine ⟨And.left,fun he => ⟨he,?_⟩⟩
  by_contra! h
  have hy := (mul_eq_zero.mp h.2).resolve_left (nonzero_two hp)
  rw [hy, zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  have heq : c = fromRoots (x,x) := by
    apply Prod.ext
    · simp only [fromRoots]
      linear_combination h.1
    · simp only [fromRoots]
      linear_combination -he - x*h.1
  rw [heq, roots_fromRoots] at hc
  simp only [insert_idem] at hc
  by_cases hxx : x = -x-x
  · simp [hxx.symm] at hc
  · simp [hxx] at hc

lemma countE (hp : 101 ≤ p) {c : Pair p}
    (hc : (roots c).card = 3 ∨ (roots c).card = 0) :
    Fintype.card (E c) = (affine c).card + 1 := by
  rw [Fintype.card_congr (show E c ≃ Option {xy : Pair p // (short c).Nonsingular xy.1 xy.2}
    from Affine.nonsingularPointEquiv (short c))]
  rw [Fintype.card_option, Fintype.card_subtype]
  simp only [smooth hp hc, affine]

section Group
variable {G : Type} [AddCommGroup G]

def dbl (G : Type) [AddCommGroup G] : G →+ G where
  toFun x := x + x
  map_add' x y := add_add_add_comm x y x y
  map_zero' := add_zero 0

def Independent (P Q : G) : Prop :=
  P ∉ (dbl G).range ∧ Q ∉ (dbl G).range ∧ P-Q ∉ (dbl G).range

lemma indep_quot {P Q : G} :
    Independent P Q ↔
      ((P : G ⧸ (dbl G).range) ≠ 0 ∧ (Q : G ⧸ (dbl G).range) ≠ 0 ∧
      (P : G ⧸ (dbl G).range) ≠ Q) := by
  simp only [Independent, ne_eq, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_iff_sub_mem]

def Separated (P Q : G) := P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧ P ≠ -Q

lemma separated_of_indep {P Q : G} (h : Independent P Q) : Separated P Q := by
  have hz := (dbl G).range.zero_mem
  refine ⟨fun e => h.1 (e.symm ▸ hz), fun e => h.2.1 (e.symm ▸ hz), ?_, ?_⟩
  · intro e
    exact h.2.2 (by rw [e,sub_self]; exact hz)
  · intro e
    exact h.2.2 ⟨-Q, by change -Q + -Q = P-Q; rw [e,sub_eq_add_neg]⟩

end Group

theorem countKernel (hp : 101 ≤ p) {c : Pair p}
    (hc : (roots c).card = 3) : Nat.card (dbl (E c)).ker = 4 := by
  have he := Affine.nonsingularPointEquivSubtype (W' := short c)
    (p := fun P => P ∈ (dbl (E c)).ker) (map_zero (dbl (E c)))
  rw [Nat.card_congr he]
  let f (xy : Pair p) := ∃ h : (short c).Nonsingular xy.1 xy.2,
    Affine.Point.some _ _ h ∈ (dbl (E c)).ker
  have hf (xy : Pair p) : f xy ↔ xy.1 ∈ roots c ∧ xy.2 = 0 := by
    have hs := smooth hp (Or.inl hc) xy.1 xy.2
    have hi (h : (short c).Nonsingular xy.1 xy.2) :
        Affine.Point.some _ _ h ∈ (dbl (E c)).ker ↔ xy.2 = 0 := by
      rw [AddMonoidHom.mem_ker]
      change Affine.Point.some _ _ h + Affine.Point.some _ _ h = 0 ↔ _
      rw [← eq_neg_iff_add_eq_zero, Affine.Point.neg_some, Affine.Point.some.injEq]
      simp only [Affine.negY, short, zero_mul, sub_zero, true_and]
      rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero]
      simp [nonzero_two hp]
    unfold f
    simp only [hi, exists_prop, hs, roots, mem_filter_univ]
    constructor
    · rintro ⟨hh,hz⟩
      exact ⟨by simpa [hz] using hh.symm, hz⟩
    · rintro ⟨hh,hz⟩
      exact ⟨by simp [hz,hh], hz⟩
  change Nat.card (Option {xy : Pair p // f xy}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  have hset : univ.filter f = roots c ×ˢ ({0} : Finset (ZMod p)) := by
    ext z; simp only [mem_filter_univ, mem_product, mem_singleton, hf]
  rw [hset, card_product, hc, card_singleton]

theorem quotient_four (hp : 101 ≤ p) {c : Pair p}
    (hc : (roots c).card = 3) : Nat.card (E c ⧸ (dbl (E c)).range) = 4 := by
  have eq := AddSubgroup.card_ker_mul_card_range (dbl (E c))
  rw [countKernel hp hc] at eq
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (((dbl (E c)).range.card_eq_card_quotient_mul_card_addSubgroup).symm.trans eq.symm)

def choices (k : ℕ) (c : Pair p) : Finset (E c × E c) :=
  univ.filter fun z => if k=3 then Independent z.1 z.2 else Separated z.1 z.2

lemma chosen_separated {k : ℕ} {c : Pair p} {z : E c × E c} (hz : z ∈ choices k c) :
    Separated z.1 z.2 := by
  have h := (mem_filter.mp hz).2
  split at h
  · exact separated_of_indep h
  · exact h

lemma split_choices (hp : 101 ≤ p) {c : Pair p} (hc : (roots c).card = 3) :
    Fintype.card (E c)^2 ≤ 4 * (choices 3 c).card := by
  let n := Fintype.card (E c)
  let D := ((dbl (E c)).range : Set (E c)).toFinset
  have hd : 4 * D.card = n := by
    have eq := AddSubgroup.card_ker_mul_card_range (dbl (E c))
    rw [countKernel hp hc] at eq
    dsimp only [D,n]
    rw [← Nat.card_eq_card_toFinset, ← Nat.card_eq_fintype_card]
    exact eq
  let U := (univ : Finset (E c))
  let R := (D ×ˢ U).image fun a => (a.1+a.2, a.2)
  let Bad := (D ×ˢ U) ∪ (U ×ˢ D) ∪ R
  have hcover : (univ : Finset (E c × E c)) ⊆ choices 3 c ∪ Bad := by
    rintro ⟨P,Q⟩ _
    rw [mem_union]
    by_cases h : Independent P Q
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by simpa using h⟩)
    right
    simp only [Independent, not_and_or, not_not] at h
    rcases h with h|h|h
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_product.mpr ⟨Set.mem_toFinset.mpr h,mem_univ _⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (mem_product.mpr ⟨mem_univ _, Set.mem_toFinset.mpr h⟩))))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(P-Q,Q),
        mem_product.mpr ⟨Set.mem_toFinset.mpr h,mem_univ _⟩,by simp⟩))
  have cover := (card_le_card hcover).trans (card_union_le _ _)
  have hR : R.card ≤ D.card*n := card_image_le.trans (by rw [card_product, card_univ])
  have b := (card_union_le ((D ×ˢ U) ∪ (U ×ˢ D)) R).trans
    (Nat.add_le_add (card_union_le _ _) hR)
  simp only [Bad, U, card_product, card_univ, Fintype.card_prod, n] at cover b
  unfold n at hd
  nlinarith [congrArg (fun x => x * Fintype.card (E c)) hd]

lemma irred_choices (c : Pair p) :
    Fintype.card (E c)^2 ≤ (choices 0 c).card + 4*Fintype.card (E c) := by
  let U := (univ : Finset (E c))
  let A := U.image fun Q => ((0 : E c),Q)
  let B := U.image fun P => (P,(0 : E c))
  let C := U.image fun P => (P,P)
  let D := U.image fun Q => (-Q,Q)
  have hcover : (univ : Finset (E c × E c)) ⊆ choices 0 c ∪ ((A ∪ B) ∪ (C ∪ D)) := by
    rintro ⟨P,Q⟩ _
    by_cases h : Separated P Q
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, by simpa using h⟩))
    simp only [Separated, not_and_or, ne_eq, not_not] at h
    rcases h with h|h|h|h
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inl (mem_image.mpr ⟨Q,mem_univ _,by simp [h]⟩))))))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_union.mpr (Or.inr (mem_image.mpr ⟨P,mem_univ _,by simp [h]⟩))))))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
        (mem_union.mpr (Or.inl (mem_image.mpr ⟨Q,mem_univ _,by simp [h]⟩))))))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
        (mem_union.mpr (Or.inr (mem_image.mpr ⟨Q,mem_univ _,by simp [h]⟩))))))
  have a : A.card ≤ U.card := card_image_le
  have b : B.card ≤ U.card := card_image_le
  have cc : C.card ≤ U.card := card_image_le
  have d : D.card ≤ U.card := card_image_le
  have hb := (card_union_le (A ∪ B) (C ∪ D)).trans
    (Nat.add_le_add ((card_union_le A B).trans (Nat.add_le_add a b))
      ((card_union_le C D).trans (Nat.add_le_add cc d)))
  have hh := ((card_le_card hcover).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left hb _)
  simp only [U, card_univ, Fintype.card_prod] at hh
  rw [sq]
  omega

end TwoMarked.Witness
