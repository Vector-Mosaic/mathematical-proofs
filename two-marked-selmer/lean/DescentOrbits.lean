import Mathlib

/-!
# Rational orbits and the kernel on H¹

Γ acts on an ambient group M, on its space X, and on the additive
stabilizer module A. We work with the rational points of one geometric
orbit, taking rationality to mean Γ-invariance. The kernel consists of
classes of locally constant crossed homomorphisms Γ → A that become
coboundaries in M. The target cohomology need only be a pointed set.
-/

noncomputable section
namespace TwoMarked.OrbitDescent

structure Datum (Γ M X A : Type) [Group Γ] [TopologicalSpace Γ] [Group M]
    [MulAction M X] [AddCommGroup A] where
  γ : Γ →* MulAut M
  χ : Γ →* Equiv.Perm X
  α : Γ → (A ≃+ A)
  compatible : ∀ σ u x, χ σ (u • x) = γ σ u • χ σ x
  lc : ∀ u, IsLocallyConstant (fun σ => γ σ u)
  base : X
  fixed : ∀ σ, χ σ base = base
  i : A → M
  i_add : ∀ a b, i (a+b) = i a * i b
  faithful : Function.Injective i
  equivariant : ∀ σ a, γ σ (i a) = i (α σ a)
  stabilizer : ∀ u : M, u • base = base ↔ ∃ a, i a = u

namespace Datum
variable {Γ M X A : Type} [Group Γ] [TopologicalSpace Γ] [Group M]
    [MulAction M X] [AddCommGroup A] (D : Datum Γ M X A)

theorem i_zero : D.i 0 = 1 := by
  have he := D.i_add 0 0
  rw [zero_add] at he
  exact (mul_left_cancel ((mul_one _).trans he)).symm

theorem i_neg (a : A) : D.i (-a) = (D.i a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.i_add,neg_add_cancel,D.i_zero]

theorem i_fixed (a : A) : D.i a • D.base = D.base :=
  (D.stabilizer _).2 ⟨a,rfl⟩

def Represents (f : Γ → A) (u : M) : Prop :=
  ∀ σ, D.γ σ u = u * D.i (f σ)

theorem fixed_of_represents {f : Γ → A} {u : M} (hu : D.Represents f u) (σ : Γ) :
    D.χ σ (u • D.base) = u • D.base := by
  rw [D.compatible,D.fixed,hu σ,mul_smul,D.i_fixed]

theorem exists_representative (u : M)
    (h : ∀ σ, D.χ σ (u • D.base) = u • D.base) :
    ∃ f, D.Represents f u := by
  have ha (σ : Γ) : ∃ a, D.i a = u⁻¹ * D.γ σ u := by
    rw [← D.stabilizer,mul_smul,← D.fixed σ,← D.compatible]
    rw [D.fixed,h,inv_smul_smul]
  choose f hf using ha
  exact ⟨f,fun σ => by rw [hf,mul_inv_cancel_left]⟩

theorem crossed_of_represents {f : Γ → A} {u : M} (hu : D.Represents f u) (σ τ : Γ) :
    f (σ * τ) = f σ + D.α σ (f τ) := by
  apply D.faithful
  apply mul_left_cancel (a := u)
  rw [← hu,map_mul,MulAut.mul_apply,hu τ,map_mul,hu σ,D.equivariant,D.i_add,mul_assoc]

theorem locally_constant_of_represents {f : Γ → A} {u : M} (hu : D.Represents f u) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (D.lc u) σ] with τ hτ
  apply D.faithful
  apply mul_left_cancel (a := u)
  rw [← hu,← hu]
  exact hτ

def Fixed (m : M) : Prop := ∀ σ, D.γ σ m = m

def SameOrbit (x y : X) : Prop := ∃ m, D.Fixed m ∧ m • x = y

def Cohomologous (f g : Γ → A) : Prop := ∃ t, ∀ σ, g σ + t = f σ + D.α σ t

theorem shift {f : Γ → A} {u : M} (hu : D.Represents f u) (t : A) :
    D.Represents (fun σ => f σ + D.α σ t - t) (u * D.i t) := by
  intro σ
  rw [map_mul,hu σ,D.equivariant]
  change u * D.i (f σ) * D.i (D.α σ t) = u * D.i t * D.i (f σ + D.α σ t - t)
  rw [mul_assoc,mul_assoc,← D.i_add,← D.i_add,add_comm t,sub_add_cancel]

theorem same_transport {f : Γ → A} {u v : M}
    (hu : D.Represents f u) (hv : D.Represents f v) : D.Fixed (v * u⁻¹) := by
  intro σ
  rw [map_mul,map_inv,hu σ,hv σ,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

theorem sameOrbit_iff {f g : Γ → A} {u v : M}
    (hu : D.Represents f u) (hv : D.Represents g v) :
    D.SameOrbit (u • D.base) (v • D.base) ↔ D.Cohomologous f g := by
  constructor
  · rintro ⟨m,hm,he⟩
    have hs : ((m*u)⁻¹ * v) • D.base = D.base := by
      rw [mul_smul,← he,← mul_smul m u,inv_smul_smul]
    obtain ⟨t,ht⟩ := (D.stabilizer _).1 hs
    have hv' : v = m*u*D.i t := by rw [ht,mul_inv_cancel_left]
    refine ⟨t,fun σ => ?_⟩
    have e := hv σ
    rw [hv',map_mul,map_mul,hm σ,hu σ,D.equivariant,← mul_assoc] at e
    apply D.faithful
    apply mul_left_cancel (a := m*u)
    rw [add_comm (g σ),D.i_add,D.i_add,← mul_assoc,← mul_assoc]
    exact e.symm
  · rintro ⟨t,ht⟩
    have hu' : D.Represents g (u * D.i t) := by
      have h : g = fun σ => f σ + D.α σ t - t :=
        funext fun σ => eq_sub_iff_add_eq.mpr (ht σ)
      rw [h]
      exact D.shift hu t
    refine ⟨_,D.same_transport hu' hv,?_⟩
    rw [mul_smul,← show (u * D.i t) • D.base = u • D.base by rw [mul_smul,D.i_fixed],
      inv_smul_smul]


/-- The action law on the stabilizer follows from the equivariant inclusion. -/
theorem action_mul (σ τ : Γ) (a : A) : D.α (σ*τ) a = D.α σ (D.α τ a) := by
  apply D.faithful
  rw [← D.equivariant,← D.equivariant,← D.equivariant,map_mul,MulAut.mul_apply]

theorem action_one (a : A) : D.α 1 a = a := by
  apply D.faithful
  rw [← D.equivariant,map_one]
  rfl

abbrev FixedPoint := {x : X // (∀ σ, D.χ σ x = x) ∧ ∃ u : M, u • D.base = x}

abbrev KernelCocycle := {f : Γ → A // IsLocallyConstant f ∧
  (∀ σ τ, f (σ * τ) = f σ + D.α σ (f τ)) ∧ ∃ u, D.Represents f u}

def orbits : Setoid D.FixedPoint where
  r x y := D.SameOrbit x.val y.val
  iseqv := by
    constructor
    · intro x
      exact ⟨1,fun σ => map_one _,one_smul _ _⟩
    · rintro x y ⟨m,hm,he⟩
      exact ⟨m⁻¹,fun σ => by rw [map_inv,hm σ],by rw [← he,inv_smul_smul]⟩
    · rintro x y z ⟨u,hu,he⟩ ⟨v,hv,hf⟩
      exact ⟨v*u,fun σ => by rw [map_mul,hv σ,hu σ],by rw [mul_smul,he,hf]⟩

def classes : Setoid D.KernelCocycle where
  r f g := D.Cohomologous f.val g.val
  iseqv := by
    constructor
    · intro f
      exact ⟨0,fun σ => by rw [map_zero]⟩
    · rintro f g ⟨a,ha⟩
      refine ⟨-a,fun σ => ?_⟩
      rw [map_neg]
      have h := ha σ
      change g.val σ + a = f.val σ + D.α σ a at h
      rw [show g.val σ = f.val σ + D.α σ a - a from eq_sub_iff_add_eq.mpr h]
      abel
    · rintro f g h ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a+b,fun σ => ?_⟩
      rw [map_add,add_comm a b,← add_assoc,hb σ,add_right_comm,ha σ]
      abel

abbrev RationalOrbits := Quotient D.orbits
abbrev Kernel := Quotient D.classes

/-- The class of a cocycle trivialized by u gives the orbit of u • base. -/
def realize (f : D.KernelCocycle) : D.FixedPoint :=
  ⟨f.property.2.2.choose • D.base,
    D.fixed_of_represents f.property.2.2.choose_spec,_,rfl⟩

theorem realize_iff (f g : D.KernelCocycle) :
    D.orbits.r (D.realize f) (D.realize g) ↔ D.classes.r f g :=
  D.sameOrbit_iff f.property.2.2.choose_spec g.property.2.2.choose_spec

def toOrbit : D.Kernel → D.RationalOrbits :=
  Quotient.map D.realize (fun f g => (D.realize_iff f g).mpr)

theorem toOrbit_bijective : Function.Bijective D.toOrbit := by
  constructor
  · intro c d
    induction c using Quotient.inductionOn with
    | _ f =>
      induction d using Quotient.inductionOn with
      | _ g =>
        intro he
        exact Quotient.sound ((D.realize_iff f g).mp (Quotient.exact he))
  · intro r
    induction r using Quotient.inductionOn with
    | _ y =>
      obtain ⟨u,hu⟩ := y.property.2
      have hr : ∀ σ, D.χ σ (u • D.base) = u • D.base := by rw [hu]; exact y.property.1
      obtain ⟨f,hf⟩ := D.exists_representative u hr
      let c : D.KernelCocycle := ⟨f,D.locally_constant_of_represents hf,
        D.crossed_of_represents hf,u,hf⟩
      refine ⟨Quotient.mk D.classes c, Quotient.sound ?_⟩
      change D.SameOrbit (c.property.2.2.choose • D.base) y.val
      rw [← hu]
      exact (D.sameOrbit_iff c.property.2.2.choose_spec hf).mpr
        ⟨0,fun σ => by rw [map_zero]⟩

def kernelEquiv : D.Kernel ≃ D.RationalOrbits :=
  Equiv.ofBijective D.toOrbit D.toOrbit_bijective


theorem commutes (a b : A) : D.i a * D.i b = D.i b * D.i a := by
  rw [← D.i_add,← D.i_add,add_comm]

theorem conjugate_act {f : Γ → A} {u : M} (hu : D.Represents f u) (a : A) (σ : Γ) :
    D.γ σ (u * D.i a * u⁻¹) = u * D.i (D.α σ a) * u⁻¹ := by
  rw [map_mul,map_mul,map_inv,hu σ,D.equivariant,mul_inv_rev,mul_assoc u,
    D.commutes,← mul_assoc,← mul_assoc,mul_inv_cancel_right]

/-- Twisting by values in the abelian stabilizer leaves its Galois
action unchanged after conjugation by a transporter. -/
theorem stabilizer_iff {f : Γ → A} {u : M} (hu : D.Represents f u) (m : M) :
    D.Fixed m ∧ m • (u • D.base) = u • D.base ↔
      ∃ a : A, (∀ σ, D.α σ a = a) ∧ m = u * D.i a * u⁻¹ := by
  constructor
  · rintro ⟨hm,he⟩
    have hs : (u⁻¹ * m * u) • D.base = D.base := by
      rw [mul_smul,mul_smul,he,inv_smul_smul]
    obtain ⟨t,ht⟩ := (D.stabilizer _).1 hs
    have hm' : m = u * D.i t * u⁻¹ := by rw [ht]; group
    refine ⟨t,fun σ => ?_,hm'⟩
    have hf := hm σ
    rw [hm',D.conjugate_act hu] at hf
    exact D.faithful (mul_left_cancel (mul_right_cancel hf))
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun σ => by rw [D.conjugate_act hu,ha σ],?_⟩
    rw [mul_smul,inv_smul_smul,mul_smul,D.i_fixed]

theorem trivial_stabilizer {f : Γ → A} {u : M} (hu : D.Represents f u)
    (ht : ∀ a, (∀ σ, D.α σ a = a) → a = 0)
    {m : M} (hm : D.Fixed m) (hs : m • (u • D.base) = u • D.base) : m = 1 := by
  obtain ⟨a,ha,rfl⟩ := (D.stabilizer_iff hu m).mp ⟨hm,hs⟩
  rw [ht a ha,D.i_zero,mul_one,mul_inv_cancel]

end Datum
end TwoMarked.OrbitDescent

#print axioms TwoMarked.OrbitDescent.Datum.sameOrbit_iff
#print axioms TwoMarked.OrbitDescent.Datum.kernelEquiv
#print axioms TwoMarked.OrbitDescent.Datum.trivial_stabilizer
