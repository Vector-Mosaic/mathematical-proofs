import Mathlib

/-!
# One lift suffices

Fix the field of one point on a torsor. The Galois differences form a list
of distinct elements of the stabilizer indexed by the embeddings of the field,
and the inclusion gives the identity. Only the equality pattern of a cocycle
is needed. In particular we do not assume its kernel is normal.

This file is independent of the proof of the Selmer mean.
-/
noncomputable section
open scoped Classical
namespace OneLift

abbrev Ω := AlgebraicClosure ℚ
abbrev Γ := Ω ≃ₐ[ℚ] Ω
abbrev FieldIn := IntermediateField ℚ Ω
abbrev Emb (L : FieldIn) := L →ₐ[ℚ] Ω

/-- Only the indicated consequence of the cocycle law is needed. -/
@[ext] structure Differences {A : Type*} (e : A) where
  val : Γ → A
  lc : IsLocallyConstant val
  at_one : val 1 = e
  same : ∀ σ τ, val σ = val τ ↔ val (τ⁻¹ * σ) = e

def restrictTo (L : FieldIn) (σ : Γ) : Emb L := σ.toAlgHom.comp L.val

/-- Extend an embedding, without assuming its source is normal. -/
def extend {L : FieldIn} (i : Emb L) : Γ :=
  AlgEquiv.ofBijective (i.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _)

@[simp] lemma restrict_extend {L : FieldIn} (i : Emb L) :
    restrictTo L (extend i) = i := by
  ext x
  exact i.liftNormal_commutes Ω x

namespace Differences

variable {A : Type*} {e : A} (z : Differences e)

/-- The subgroup fixing the chosen lift. -/
def kernel : ClosedSubgroup Γ where
  carrier := {σ | z.val σ = e}
  one_mem' := z.at_one
  mul_mem' := by
    intro a b ha hb
    change z.val a = e at ha
    change z.val b = e at hb
    change z.val (a * b) = e
    apply Eq.trans _ ha
    exact (z.same _ _).mpr (by simpa using hb)
  inv_mem' := by
    intro a ha
    change z.val a = e at ha
    simpa using (z.same 1 a).mp (z.at_one.trans ha.symm)
  isClosed' := z.lc.isClosed_fiber e

def fieldOf : FieldIn := IntermediateField.fixedField z.kernel.toSubgroup

lemma fixes : z.fieldOf.fixingSubgroup = z.kernel.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField z.kernel

instance finiteFieldOf : FiniteDimensional ℚ z.fieldOf := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [z.fixes]
  exact z.lc.isOpen_fiber e

lemma agree {L : FieldIn} (h : z.fieldOf = L) (σ τ : Γ) :
    z.val σ = z.val τ ↔ restrictTo L σ = restrictTo L τ := by
  subst L
  rw [z.same]
  change τ⁻¹ * σ ∈ z.kernel.toSubgroup ↔ _
  rw [← z.fixes, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro k
    ext x
    exact τ.symm_apply_eq.mp (k x x.property)
  · intro k x hx
    have q := DFunLike.congr_fun k (⟨x,hx⟩ : z.fieldOf)
    change σ x = τ x at q
    change τ.symm (σ x) = x
    exact τ.symm_apply_eq.mpr q

def list {L : FieldIn} (h : z.fieldOf = L) : Emb L ↪ A where
  toFun i := z.val (extend i)
  inj' := by
    intro i j hi
    simpa using (z.agree h _ _).mp hi

@[simp] lemma at_restriction {L : FieldIn} (h : z.fieldOf = L) (σ : Γ) :
    z.list h (restrictTo L σ) = z.val σ :=
  (z.agree h _ _).mpr (restrict_extend _)

lemma degree [Fintype A] :
    Module.finrank ℚ z.fieldOf ≤ Fintype.card A := by
  rw [← AlgHom.card ℚ z.fieldOf Ω]
  exact Fintype.card_le_of_embedding (z.list rfl)

variable {L : FieldIn}

/-- Delete the inclusion from the domain and the identity from the range. -/
def tail (z : Differences e) (h : z.fieldOf = L) :
    {i : Emb L // i ≠ restrictTo L 1} ↪ {a : A // a ≠ e} where
  toFun i := ⟨z.list h i, fun hi =>
    i.property ((z.list h).injective
      (hi.trans ((z.at_restriction h 1).trans z.at_one).symm))⟩
  inj' := by
    intro i j hij
    exact Subtype.ext ((z.list h).injective (congrArg Subtype.val hij))

lemma tail_injective (L : FieldIn) :
    Function.Injective (fun z : {z : Differences e // z.fieldOf = L} =>
      z.val.tail z.property) := by
  rintro ⟨z,h⟩ ⟨w,k⟩ he
  change z.tail h = w.tail k at he
  refine Subtype.ext (Differences.ext (funext fun σ => ?_))
  by_cases ht : restrictTo L σ = restrictTo L 1
  · exact ((z.agree h _ _).mpr ht).trans <| z.at_one.trans
      (w.at_one.symm.trans ((w.agree k _ _).mpr ht).symm)
  · let i : {j : Emb L // j ≠ restrictTo L 1} := ⟨restrictTo L σ, ht⟩
    have v := congrArg (fun f : {j : Emb L // j ≠ restrictTo L 1} ↪ {a : A // a ≠ e} =>
      (f i).val) he
    have equal : z.list h (restrictTo L σ) = w.list k (restrictTo L σ) := v
    simpa only [at_restriction] using equal

private lemma card_rest (B : Type*) [Fintype B] (b : B) :
    Fintype.card {a : B // a ≠ b} = Fintype.card B - 1 := by
  rw [Fintype.card_subtype_compl (fun a : B => a = b), Fintype.card_subtype_eq]

/-- All possible difference functions for one embedded field.
There are at most (k-1)! of them for a k-element stabilizer. -/
theorem count [Fintype A] (e : A) (L : FieldIn) [FiniteDimensional ℚ L] :
    Finite {z : Differences e // z.fieldOf = L} ∧
    Nat.card {z : Differences e // z.fieldOf = L} ≤ (Fintype.card A - 1).factorial := by
  have hi := tail_injective (e := e) L
  refine ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective _ hi).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  rw [card_rest A e, card_rest (Emb L) (restrictTo L 1)]
  generalize Fintype.card (Emb L) - 1 = d
  generalize Fintype.card A - 1 = k
  by_cases h : d ≤ k
  · exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (k - d))).trans_eq
      (Nat.factorial_mul_descFactorial h)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    exact Nat.zero_le _

end Differences

/-- For a finite set of fields, sum the fibre bounds. The indexing type
can be infinite a priori. -/
theorem count_family {A I : Type*} [Fintype A] {e : A}
    (z : I → Differences e) (separate : Function.Injective z)
    (fields : Finset FieldIn) (cover : ∀ i, (z i).fieldOf ∈ fields) :
    Finite I ∧ Nat.card I ≤ (Fintype.card A - 1).factorial * fields.card := by
  let B := fun L : FieldIn => {c : Differences e // c.fieldOf = L}
  have bound (L) : Finite (B L) ∧ Nat.card (B L) ≤ (Fintype.card A - 1).factorial := by
    by_cases h : Nonempty (B L)
    · obtain ⟨c,hc⟩ := h.some
      subst L
      exact Differences.count e c.fieldOf
    · let : IsEmpty (B L) := not_nonempty_iff.mp h
      exact ⟨inferInstance, by simp⟩
  let tag : I → (L : fields) × B L.val := fun i => ⟨⟨(z i).fieldOf,cover i⟩, z i,rfl⟩
  have ht : Function.Injective tag := by
    intro i j h
    exact separate (congrArg (fun t : (L : fields) × B L.val => t.2.val) h)
  let (L : fields) : Fintype (B L.val) := @Fintype.ofFinite _ (bound L.val).1
  refine ⟨Finite.of_injective tag ht, (Nat.card_le_card_of_injective tag ht).trans ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  calc
    _ ≤ ∑ _L : fields, (Fintype.card A - 1).factorial := Finset.sum_le_sum fun L _ =>
      Fintype.card_eq_nat_card.trans_le (bound L.val).2
    _ = _ := by simp [mul_comm]

section Transporters
variable {V : Type*}

/-- A transformation from x to a rational vector. All its conjugates
take x to the same vector. -/
structure Lift (U : Type*) [Group U] [MulDistribMulAction Γ U] (x : V) [MulAction U V] where
  g : U
  lc : IsLocallyConstant (fun σ : Γ => σ • g)
  rational : ∀ σ : Γ, (σ • g) • x = g • x

namespace Lift
variable {U : Type*} [Group U] [MulDistribMulAction Γ U] [MulAction U V]
variable {x : V} (l : Lift U x)

def differences : Differences (1 : MulAction.stabilizer U x) where
  val σ := ⟨l.g⁻¹ * σ • l.g, by
    change (l.g⁻¹ * σ • l.g) • x = x
    rw [mul_smul, l.rational, inv_smul_smul]⟩
  lc := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    exact (l.lc.eventually_eq σ).mono fun τ ht =>
      Subtype.ext (congrArg (l.g⁻¹ * ·) ht)
  at_one := Subtype.ext (by change l.g⁻¹ * (1 : Γ) • l.g = 1; simp)
  same := by
    intro σ τ
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change l.g⁻¹ * σ • l.g = l.g⁻¹ * τ • l.g ↔ l.g⁻¹ * (τ⁻¹ * σ) • l.g = 1
    simp only [mul_right_inj, inv_mul_eq_one, mul_smul, eq_inv_smul_iff]
    exact eq_comm

/-- The field used in the count is exactly the field generated by the
coordinates of the transformation in any equivariant faithful realization. -/
theorem field_eq_adjoin {α : Type*} (entries : U ↪ (α → Ω))
    (act : ∀ (σ : Γ) i, entries (σ • l.g) i = σ (entries l.g i)) :
    l.differences.fieldOf = IntermediateField.adjoin ℚ (Set.range (entries l.g)) := by
  let L := IntermediateField.adjoin ℚ (Set.range (entries l.g))
  suffices h : l.differences.kernel.toSubgroup = L.fixingSubgroup by
    exact (congrArg IntermediateField.fixedField h).trans
      (InfiniteGalois.fixedField_fixingSubgroup L)
  ext σ
  change l.differences.val σ = 1 ↔ _
  rw [Subtype.ext_iff, IntermediateField.mem_fixingSubgroup_iff]
  change l.g⁻¹ * σ • l.g = 1 ↔ ∀ t ∈ L, σ t = t
  rw [inv_mul_eq_one]
  constructor
  · intro k t ht
    have he : restrictTo L σ = L.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨i, rfl⟩
      exact (act σ i).symm.trans (congrFun (congrArg entries k.symm) i)
    exact DFunLike.congr_fun he (⟨t,ht⟩ : L)
  · intro k
    apply entries.injective
    funext i
    exact (k _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))).symm.trans
      (act σ i).symm

/-- Equality of the two lists descends the change of coordinates. -/
theorem descend {m : Lift U x} (h : l.differences = m.differences) :
    ∃ u : U, (∀ σ : Γ, σ • u = u) ∧ u • (l.g • x) = m.g • x := by
  refine ⟨m.g * l.g⁻¹, ?_, by rw [mul_smul, inv_smul_smul]⟩
  intro σ
  have k : l.g⁻¹ * σ • l.g = m.g⁻¹ * σ • m.g :=
    congrArg (fun z => (Differences.val z σ).val) h
  rw [smul_mul', smul_inv', (inv_mul_eq_iff_eq_mul.mp k.symm)]
  group

/-- At most six rational orbits per embedded field when the geometric
stabilizer has order four. Only fields of degree at most four occur. -/
theorem four {I : Type*} [Fintype (MulAction.stabilizer U x)]
    (size : Fintype.card (MulAction.stabilizer U x) = 4) (f : I → Lift U x)
    (apart : ∀ i j (u : U), (∀ σ : Γ, σ • u = u) →
      u • ((f i).g • x) = (f j).g • x → i = j)
    (fields : Finset FieldIn) (cover : ∀ i, (f i).differences.fieldOf ∈ fields) :
    (∀ i, Module.finrank ℚ (f i).differences.fieldOf ≤ 4) ∧
    Finite I ∧ Nat.card I ≤ 6 * fields.card := by
  have hi : Function.Injective (fun i => (f i).differences) := by
    intro i j h
    obtain ⟨u,hu,he⟩ := (f i).descend (m := f j) h
    exact apart i j u hu he
  refine ⟨fun i => (f i).differences.degree.trans_eq size, ?_⟩
  have h := count_family _ hi fields cover
  rw [size] at h
  exact h

end Lift
end Transporters

#print axioms OneLift.Lift.field_eq_adjoin
#print axioms OneLift.Lift.four

end OneLift
