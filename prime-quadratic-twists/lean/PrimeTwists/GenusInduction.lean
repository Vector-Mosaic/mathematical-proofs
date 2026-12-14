module

public import PrimeTwists.Quadratic
public import Mathlib.RepresentationTheory.FiniteIndex

@[expose] public section

/-!
# Induction of a genus character

The characters attached to D and d agree on the subgroup fixing the
product of their square roots. When D d is negative, complex conjugation
represents the other coset. In the function model for induction, the two
quadratic characters themselves are a basis. Right translation acts
diagonally in this basis.

The last step uses the finite-index isomorphism from induction to
coinduction, so the splitting also holds for the tensor definition of
induction.
-/

noncomputable section

namespace PrimeTwists

open CategoryTheory

namespace GenusInduction

variable {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)

/-- Absolute Galois subgroup of the product quadratic field. -/
def subgroup : Subgroup GQ := (qD.χ * qd.χ).ker

theorem mem_subgroup_iff (x : GQ) : x ∈ subgroup qD qd ↔ qD.χ x = qd.χ x := by
  change qD.χ x * qd.χ x = 1 ↔ _
  rw [mul_eq_one_iff_eq_inv]
  rcases Int.units_eq_one_or (qd.χ x) with h | h <;> simp [h]

theorem fixes_product_iff (x : GQ) :
    x (qD.root * qd.root) = qD.root * qd.root ↔ x ∈ subgroup qD qd :=
  (qD.mul qd).fix_iff x

theorem subgroup_open : IsOpen (subgroup qD qd : Set GQ) :=
  (isOpen_discrete ({1} : Set ℤˣ)).preimage (qD.continuous.mul qd.continuous)

/-- Complex conjugation changes the sign of the product root. -/
theorem exists_odd (hneg : D * d < 0) : ∃ c : GQ, (qD.χ * qd.χ) c = -1 := by
  let ι := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom
  obtain ⟨c, hc⟩ := exists_conjugation ι
  exact ⟨c, (qD.mul qd).at_conj_neg hc hneg⟩

private theorem two_cosets {c : GQ} (hc : (qD.χ * qd.χ) c = -1) (x : GQ) :
    x * c⁻¹ ∈ subgroup qD qd ∨ x ∈ subgroup qD qd := by
  rcases Int.units_eq_one_or ((qD.χ * qd.χ) x) with hx | hx
  · exact Or.inr hx
  · left
    change (qD.χ * qd.χ) (x * c⁻¹) = 1
    rw [map_mul, map_inv, hx, hc, mul_inv_cancel]

theorem index_two (hneg : D * d < 0) : (subgroup qD qd).index = 2 := by
  obtain ⟨c, hc⟩ := exists_odd qD qd hneg
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨c⁻¹, ?_, two_cosets qD qd hc⟩
  intro h
  have he : (qD.χ * qd.χ) c = 1 := (subgroup qD qd).inv_mem_iff.mp h
  have hbad := congrArg (fun u : ℤˣ => (u : ℤ)) (hc.symm.trans he)
  norm_num at hbad

/-- A sign character acting on a complex line. -/
def line {K : Type*} [Group K] (χ : K →* ℤˣ) : Representation ℂ K ℂ where
  toFun x := ((χ x : ℤ) : ℂ) • LinearMap.id
  map_one' := by
    apply LinearMap.ext
    intro z
    change ((χ 1 : ℤ) : ℂ) * z = z
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    change ((χ (x * y) : ℤ) : ℂ) * z = ((χ x : ℤ) : ℂ) * (((χ y : ℤ) : ℂ) * z)
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc]

/-- The common restriction to the index-two subgroup. -/
def common : Representation ℂ (subgroup qD qd) ℂ :=
  line (qD.χ.comp (subgroup qD qd).subtype)

theorem common_eq : common qD qd = line (qd.χ.comp (subgroup qD qd).subtype) := by
  unfold common
  apply congrArg line
  exact MonoidHom.ext fun h => (mem_subgroup_iff qD qd h).mp h.property

/-- The direct sum of the two character lines, with its ordered coordinates. -/
def diagonal : Representation ℂ GQ (ℂ × ℂ) := (line qD.χ).prod (line qd.χ)

/-- The functions f with f(h x) = χ_D(h) f(x) for h in the subgroup. -/
abbrev functions := Representation.coindV (subgroup qD qd).subtype (common qD qd)

/-- The action is right translation, (g f)(x) = f(x g). -/
abbrev translation := Representation.coind (subgroup qD qd).subtype (common qD qd)

theorem translation_apply (g : GQ) (f : functions qD qd) (x : GQ) :
    (translation qD qd g f).val x = f.val (x * g) := rfl

theorem functions_ext {c : GQ} (hc : (qD.χ * qd.χ) c = -1) {f g : functions qD qd}
    (h1 : f.val 1 = g.val 1) (hc' : f.val c = g.val c) : f = g := by
  have step (h : subgroup qD qd) (y : GQ) (hy : f.val y = g.val y) :
      f.val (h.val * y) = g.val (h.val * y) := by
    exact (f.property h y).trans ((congrArg (common qD qd h) hy).trans (g.property h y).symm)
  apply Subtype.ext
  funext x
  rcases two_cosets qD qd hc x with hm | hm
  · simpa using step ⟨x * c⁻¹, hm⟩ c hc'
  · simpa using step ⟨x, hm⟩ 1 h1

/-- Synthesize the function from its two character coordinates. -/
def combine : (ℂ × ℂ) →ₗ[ℂ] functions qD qd where
  toFun z := ⟨fun x => ((qD.χ x : ℤ) : ℂ) * z.1 + ((qd.χ x : ℤ) : ℂ) * z.2, by
    intro h x
    change ((qD.χ (h.val * x) : ℤ) : ℂ) * z.1 + ((qd.χ (h.val * x) : ℤ) : ℂ) * z.2 =
      ((qD.χ h.val : ℤ) : ℂ) * (((qD.χ x : ℤ) : ℂ) * z.1 + ((qd.χ x : ℤ) : ℂ) * z.2)
    rw [map_mul, map_mul, (mem_subgroup_iff qD qd h).mp h.property, Units.val_mul,
      Units.val_mul, Int.cast_mul, Int.cast_mul, mul_add, mul_assoc, mul_assoc]⟩
  map_add' z w := by
    apply Subtype.ext
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' a z := by
    apply Subtype.ext
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- Evaluate on the two coset representatives, then take the two signed
half-sums. This is the inverse of the character expansion. -/
def coordinates (c : GQ) (f : functions qD qd) : ℂ × ℂ :=
  ((f.val 1 + ((qD.χ c : ℤ) : ℂ) * f.val c) / 2,
   (f.val 1 + ((qd.χ c : ℤ) : ℂ) * f.val c) / 2)

theorem coordinates_inverse {c : GQ} (hc : (qD.χ * qd.χ) c = -1) :
    Function.LeftInverse (coordinates qD qd c) (combine qD qd) ∧
    Function.RightInverse (coordinates qD qd c) (combine qD qd) := by
  have h : (qD.χ c : ℤ) * (qd.χ c : ℤ) = -1 := congrArg (fun u : ℤˣ => (u : ℤ)) hc
  have hsign : qd.χ c = -qD.χ c := by
    apply Units.ext
    rcases Int.units_eq_one_or (qD.χ c) with hD | hD <;> simpa [hD] using h
  constructor
  · intro z
    apply Prod.ext
    all_goals
      rcases Int.units_eq_one_or (qD.χ c) with hD | hD <;>
        norm_num [coordinates, combine, hsign, hD] <;> ring
  · intro f
    apply functions_ext qD qd hc
    all_goals
      rcases Int.units_eq_one_or (qD.χ c) with hD | hD <;>
        norm_num [coordinates, combine, hsign, hD] <;> ring

/-- The function model splits equivariantly by the two character lines. -/
def functionEquiv (hneg : D * d < 0) : (translation qD qd).Equiv (diagonal qD qd) := by
  let c := (exists_odd qD qd hneg).choose
  have hi := coordinates_inverse qD qd (exists_odd qD qd hneg).choose_spec
  let e : (ℂ × ℂ) ≃ₗ[ℂ] functions qD qd :=
    { combine qD qd with
      invFun := coordinates qD qd c
      left_inv := hi.1
      right_inv := hi.2 }
  refine (Representation.Equiv.mk (ρ := diagonal qD qd) (σ := translation qD qd) e ?_).symm
  intro g
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext x
  change ((qD.χ x : ℤ) : ℂ) * (((qD.χ g : ℤ) : ℂ) * z.1) +
      ((qd.χ x : ℤ) : ℂ) * (((qd.χ g : ℤ) : ℂ) * z.2) =
    ((qD.χ (x * g) : ℤ) : ℂ) * z.1 + ((qd.χ (x * g) : ℤ) : ℂ) * z.2
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
    mul_assoc, mul_assoc]

theorem functionEquiv_symm_apply (hneg : D * d < 0) (z : ℂ × ℂ) (x : GQ) :
    ((functionEquiv qD qd hneg).symm z).val x =
      ((qD.χ x : ℤ) : ℂ) * z.1 + ((qd.χ x : ℤ) : ℂ) * z.2 := rfl

/-- In this finite-index model every equivariant function is continuous. -/
theorem functions_continuous (hneg : D * d < 0) (f : functions qD qd) : Continuous f.val := by
  let e := functionEquiv qD qd hneg
  have hexp : f.val = fun x =>
      ((qD.χ x : ℤ) : ℂ) * (e f).1 + ((qd.χ x : ℤ) : ℂ) * (e f).2 := by
    funext x
    rw [← functionEquiv_symm_apply qD qd hneg (e f) x]
    exact congrArg (fun u : functions qD qd => u.val x) (e.symm_apply_apply f).symm
  have hcast : Continuous (fun u : ℤˣ => ((u : ℤ) : ℂ)) := continuous_of_discreteTopology
  rw [hexp]
  exact ((hcast.comp qD.continuous).mul continuous_const).add
    ((hcast.comp qd.continuous).mul continuous_const)

end GenusInduction

open GenusInduction

/-- Inducing the common sign character of the imaginary quadratic field
gives the sum of the two rational quadratic characters. -/
def genus_induction {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)
    (hneg : D * d < 0) :
    Rep.ind (subgroup qD qd).subtype (Rep.of (common qD qd)) ≅ Rep.of (diagonal qD qd) := by
  classical
  let : (subgroup qD qd).FiniteIndex := ⟨by rw [index_two qD qd hneg]; decide⟩
  exact Rep.indCoindIso (Rep.of (common qD qd)) ≪≫ Rep.mkIso (functionEquiv qD qd hneg)

#print axioms GenusInduction.fixes_product_iff
#print axioms GenusInduction.index_two
#print axioms GenusInduction.functionEquiv
#print axioms GenusInduction.functions_continuous
#print axioms genus_induction

end PrimeTwists
