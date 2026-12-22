import Statement
import D4Coordinates
import OrbitLists

/-!
# From a Selmer representative to a list of conjugates

The only import from the original project is its statement. We count the
classes through representative cocycles on the absolute Galois group.
No appeal to the mean or to a bound on the number of fields occurs here.
-/
noncomputable section
open scoped Classical
open MarkedMean OneLift WeierstrassCurve.Affine

namespace SelmerLists

theorem same_curve (A : Label) : D4Coordinates.curve A = curve A := rfl

abbrev Two (W : WeierstrassCurve Ω) := {P : W.toAffine.Point // P + P = 0}

/-- The geometric two-torsion has at most four elements. -/
theorem at_most_four (W : WeierstrassCurve Ω) :
    Finite (Two W) ∧ Nat.card (Two W) ≤ 4 := by
  let f := W.twoTorsionPolynomial.toPoly
  have hdeg : f.natDegree = 3 :=
    Cubic.natDegree_of_a_ne_zero (P := W.twoTorsionPolynomial) (show (4 : Ω) ≠ 0 by norm_num)
  have hn : f ≠ 0 := by
    intro h
    rw [h,Polynomial.natDegree_zero] at hdeg
    contradiction
  let roots := f.roots.toFinset
  let u : Two W → Option roots := fun
    | ⟨.zero,_⟩ => none
    | ⟨.some x _ h,hP⟩ => some ⟨x, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hn).mpr
          (Point.isRoot_twoTorsionPolynomial_of_add_self h hP))⟩
  have inj : Function.Injective u := by
    rintro ⟨_ | ⟨x,y,h⟩,hp⟩ ⟨_ | ⟨s,t,k⟩,hq⟩ eq
    · rfl
    · contradiction
    · contradiction
    · have hs : x = s := congrArg Subtype.val (Option.some.inj eq)
      subst s
      refine Subtype.ext ?_
      rcases Point.eq_or_eq_neg_of_xRep_eq_xRep
          (P := .some x y h) (Q := .some x t k) rfl with e|e
      · exact e
      · exact e.trans (neg_eq_of_add_eq_zero_left hq)
  refine ⟨Finite.of_injective u inj, (Nat.card_le_card_of_injective u inj).trans ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]
  have h : roots.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  omega

variable {A : Label}

abbrev T (A : Label) := Two ((curve A).toAffine.baseChange Ω)
def identity (A : Label) : T A := ⟨0,zero_add 0⟩

def encode (z : {z : Cochain A // admissible z}) : Differences (identity A) where
  val σ := ⟨z.val σ, z.property.1.2.1 σ⟩
  lc := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    exact (z.property.1.1.eventually_eq σ).mono fun _ h => Subtype.ext h
  at_one := by
    apply Subtype.ext
    have h : z.val 1 = z.val 1 + act A 1 (z.val 1) := by
      simpa only [one_mul] using z.property.1.2.2 1 1
    have hz : act A 1 (z.val 1) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact Point.map_injective (W' := (curve A).toAffine) (1 : G).toAlgHom
      (hz.trans (map_zero _).symm)
  same := by
    intro σ τ
    change (⟨z.val σ, _⟩ : T A) = ⟨z.val τ, _⟩ ↔ _
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change z.val σ = z.val τ ↔ z.val (τ⁻¹ * σ) = 0
    have h : z.val σ = z.val τ + act A τ (z.val (τ⁻¹ * σ)) := by
      simpa only [mul_inv_cancel_left] using z.property.1.2.2 τ (τ⁻¹ * σ)
    rw [h, add_eq_left]
    exact (map_eq_zero_iff (act A τ)
      (Point.map_injective (W' := (curve A).toAffine) τ.toAlgHom))

/-- The field attached to the chosen representative of a Selmer class.
A different representative may change this field. -/
def fieldOf (c : Sel₂ A) := (encode c.out).fieldOf

theorem degree (c : Sel₂ A) :
    FiniteDimensional ℚ (fieldOf c) ∧ Module.finrank ℚ (fieldOf c) ≤ 4 := by
  obtain ⟨hf,h⟩ := at_most_four ((curve A).toAffine.baseChange Ω)
  let _ : Fintype (T A) := Fintype.ofFinite _
  exact ⟨(encode c.out).finiteFieldOf,
    (encode c.out).degree.trans (Fintype.card_eq_nat_card.trans_le h)⟩

lemma distinct : Function.Injective (fun c : Sel₂ A => encode c.out) := by
  intro c d h
  have k : c.out = d.out := by
    apply Subtype.ext
    funext σ
    exact congrArg (fun z => (Differences.val z σ).val) h
  exact Quotient.out_injective k

/-- The number of classes with a chosen field in B is at most 6 times
the size of B. No hypothesis on the number of fields is needed. -/
theorem over_fields (A : Label) (B : Finset FieldIn) :
    Finite {c : Sel₂ A // fieldOf c ∈ B} ∧
    Nat.card {c : Sel₂ A // fieldOf c ∈ B} ≤ 6 * B.card := by
  obtain ⟨hf,h⟩ := at_most_four ((curve A).toAffine.baseChange Ω)
  let _ : Fintype (T A) := Fintype.ofFinite _
  have hi := distinct (A := A) |>.comp
    (Subtype.val_injective (p := fun c => fieldOf c ∈ B))
  obtain ⟨fin,hb⟩ := count_family _ hi B fun c => c.property
  have n : (Fintype.card (T A) - 1).factorial ≤ 6 :=
    (Nat.factorial_le (Nat.sub_le_sub_right
      (Fintype.card_eq_nat_card.trans_le h) 1)).trans (by decide)
  exact ⟨fin, hb.trans (Nat.mul_le_mul_right _ n)⟩

/-- A finite set containing the fields of all chosen representatives
bounds the entire Selmer group. -/
theorem bound (A : Label) (B : Finset FieldIn) (hB : ∀ c : Sel₂ A, fieldOf c ∈ B) :
    Finite (Sel₂ A) ∧ Nat.card (Sel₂ A) ≤ 6 * B.card := by
  have k : Function.Injective (fun c : Sel₂ A =>
      (⟨c,hB c⟩ : {c : Sel₂ A // fieldOf c ∈ B})) :=
    fun _ _ h => congrArg Subtype.val h
  obtain ⟨hf,n⟩ := over_fields A B
  exact ⟨Finite.of_injective _ k, (Nat.card_le_card_of_injective _ k).trans n⟩

#print axioms same_curve
#print axioms degree
#print axioms over_fields
#print axioms bound

end SelmerLists
