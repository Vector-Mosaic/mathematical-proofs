import Mathlib
import TwoMarked

/-!
# A cohomological 2-Selmer count on the marked labels

The kernel of restriction to H¹(Q_v,E) at every place is expressed directly
on locally constant crossed homomorphisms to E[2]. Local trivializations
belong to the full geometric point group. Only the global coboundaries use
two-torsion witnesses. The construction uses only Mathlib and TwoMarked.
-/

noncomputable section
open scoped Classical
open Filter Topology WeierstrassCurve.Affine

namespace TwoMarked.Selmer

abbrev K := AlgebraicClosure ℚ
abbrev G := K ≃ₐ[ℚ] K
abbrev Points (x : Label) (F : Type) [Field F] :=
  ((model x).toAffine.baseChange F).Point
abbrev Cochain (x : Label) := G → Points x K

def act (x : Label) (σ : G) : Points x K →+ Points x K :=
  Point.map (W' := (model x).toAffine) σ.toAlgHom

theorem act_mul (x : Label) (σ τ : G) (P : Points x K) :
    act x (σ * τ) P = act x σ (act x τ P) :=
  (Point.map_map (W' := (model x).toAffine) τ.toAlgHom σ.toAlgHom P).symm

/-- In the Krull topology algebraic coordinates are locally constant. -/
theorem act_lc (x : Label) (P : Points x K) :
    IsLocallyConstant (fun σ => act x σ P) := by
  rcases P with _ | ⟨a, b, hab⟩
  · exact IsLocallyConstant.const 0
  refine (IsLocallyConstant.iff_eventually_eq _).2 (fun σ => ?_)
  have lc (t : K) : IsLocallyConstant (fun τ : G => τ t) := by
    let L := IntermediateField.adjoin ℚ ({t} : Set K)
    let : FiniteDimensional ℚ L :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun γ => ?_
    have hopen := L.fixingSubgroup_isOpen.preimage (continuous_const_mul γ⁻¹)
    have hγ : γ ∈ (fun θ => γ⁻¹ * θ) ⁻¹' (L.fixingSubgroup : Set G) := by simp
    filter_upwards [hopen.eventually_mem hγ] with θ hθ
    have h := (L.mem_fixingSubgroup_iff (γ⁻¹ * θ)).mp hθ t
      (IntermediateField.mem_adjoin_simple_self ℚ t)
    have h' : (γ * (γ⁻¹ * θ)) t = γ t := congrArg γ h
    rwa [mul_inv_cancel_left] at h'
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (lc a) σ,
    (IsLocallyConstant.iff_eventually_eq _).mp (lc b) σ] with τ ha hb
  simp only [act, Point.map_some, Point.some.injEq]
  exact ⟨ha,hb⟩

section Localization

variable (F : Type) [Field F] [CharZero F]

abbrev LocalGroup := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

/-- Choose an actual embedding into the algebraic closure at this place. -/
def embedding : K →ₐ[ℚ] AlgebraicClosure F :=
  IsAlgClosed.lift (R := ℚ) (S := K) (M := AlgebraicClosure F)

/-- Restrict a local automorphism along the chosen embedding. -/
def restrict (τ : LocalGroup F) : G :=
  letI : Algebra K (AlgebraicClosure F) := (embedding F).toRingHom.toAlgebra
  (τ.restrictScalars ℚ).restrictNormal K

theorem restrict_apply (τ : LocalGroup F) (a : K) :
    embedding F (restrict F τ a) = τ (embedding F a) := by
  let : Algebra K (AlgebraicClosure F) := (embedding F).toRingHom.toAlgebra
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) K a

theorem restrict_mul (σ τ : LocalGroup F) :
    restrict F (σ * τ) = restrict F σ * restrict F τ := by
  apply AlgEquiv.ext
  intro a
  apply (embedding F).injective
  change embedding F (restrict F (σ * τ) a) = embedding F (restrict F σ (restrict F τ a))
  rw [restrict_apply, restrict_apply, restrict_apply]
  rfl

def push (x : Label) : Points x K →+ Points x (AlgebraicClosure F) :=
  Point.map (W' := (model x).toAffine) (embedding F)

def localAct (x : Label) (τ : LocalGroup F) :
    Points x (AlgebraicClosure F) →+ Points x (AlgebraicClosure F) :=
  Point.map (W' := (model x).toAffine) (τ.restrictScalars ℚ).toAlgHom

theorem equivariant (x : Label) (τ : LocalGroup F) (P : Points x K) :
    push F x (act x (restrict F τ) P) = localAct F x τ (push F x P) := by
  have h : (embedding F).comp (restrict F τ).toAlgHom =
      (τ.restrictScalars ℚ).toAlgHom.comp (embedding F) :=
    AlgHom.ext (restrict_apply F τ)
  unfold push act localAct
  rw [Point.map_map, Point.map_map, h]

end Localization

/-- Continuity into the discrete group E[2] is local constancy.
This is Z¹(Q,E[2]) represented using values in the ambient point group. -/
def cocycles (x : Label) : AddSubgroup (Cochain x) where
  carrier := {c | IsLocallyConstant c ∧ (∀ σ, c σ + c σ = 0) ∧
    ∀ σ τ, c (σ * τ) = c σ + act x σ (c τ)}
  zero_mem' := by
    refine ⟨IsLocallyConstant.const 0, ?_, ?_⟩ <;> intros <;> simp
  add_mem' := by
    rintro f g ⟨lf,tf,hf⟩ ⟨lg,tg,hg⟩
    refine ⟨lf.add lg, ?_, ?_⟩
    · intro σ
      simp only [Pi.add_apply]
      rw [add_add_add_comm,tf,tg,zero_add]
    · intro σ τ
      simp only [Pi.add_apply,hf,hg,map_add]
      abel
  neg_mem' := by
    rintro f ⟨lf,tf,hf⟩
    refine ⟨lf.neg, ?_, ?_⟩
    · intro σ
      rw [Pi.neg_apply, ← neg_add, tf, neg_zero]
    · intro σ τ
      simp only [Pi.neg_apply,hf,map_neg,neg_add]

/-- After restriction to a local Galois group the cochain is a coboundary
in E. There is no requirement that this local witness P be two-torsion. -/
def trivialAt (F : Type) [Field F] [CharZero F] (x : Label) : AddSubgroup (Cochain x) where
  carrier := {c | ∃ P : Points x (AlgebraicClosure F), ∀ τ : LocalGroup F,
    push F x (c (restrict F τ)) = localAct F x τ P - P}
  zero_mem' := by
    exact ⟨0, fun τ => by simp⟩
  add_mem' := by
    rintro f g ⟨P,hP⟩ ⟨Q,hQ⟩
    refine ⟨P+Q, fun τ => ?_⟩
    rw [Pi.add_apply, map_add, hP, hQ, map_add]
    abel
  neg_mem' := by
    rintro f ⟨P,hP⟩
    refine ⟨-P, fun τ => ?_⟩
    rw [Pi.neg_apply, map_neg, hP, map_neg]
    abel

def finiteAt (p : Nat.Primes) (x : Label) : AddSubgroup (Cochain x) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  trivialAt (Padic p.val) x

def everywhere (x : Label) : AddSubgroup (Cochain x) :=
  cocycles x ⊓ trivialAt ℝ x ⊓ ⨅ p : Nat.Primes, finiteAt p x

def torsion (x : Label) : AddSubgroup (Points x K) where
  carrier := {T | T + T = 0}
  zero_mem' := add_zero _
  add_mem' := by
    intro P Q hP hQ
    change P + Q + (P + Q) = 0
    change P + P = 0 at hP
    change Q + Q = 0 at hQ
    rw [add_add_add_comm,hP,hQ,add_zero]
  neg_mem' := by
    intro P hP
    change P + P = 0 at hP
    change -P + -P = 0
    rw [← neg_add,hP,neg_zero]

/-- All global two-torsion coboundaries belong to the kernel. -/
theorem coboundary_mem (x : Label) (T : Points x K) (hT : T + T = 0) :
    (fun σ => act x σ T - T) ∈ everywhere x := by
  have loc (F : Type) [Field F] [CharZero F] :
      (fun σ => act x σ T - T) ∈ trivialAt F x := by
    refine ⟨push F x T, fun τ => ?_⟩
    rw [map_sub, equivariant]
  refine AddSubgroup.mem_inf.mpr
    ⟨AddSubgroup.mem_inf.mpr ⟨?_,loc ℝ⟩, AddSubgroup.mem_iInf.mpr ?_⟩
  · refine ⟨(act_lc x T).comp (fun P => P - T), ?_, ?_⟩
    · intro σ
      rw [sub_add_sub_comm, ← map_add,hT,map_zero,sub_zero]
    · intro σ τ
      simp only [act_mul, map_sub]
      abel
  · intro p
    let : Fact p.val.Prime := ⟨p.property⟩
    exact loc (Padic p.val)

def coboundary (x : Label) : torsion x →+ everywhere x where
  toFun T := ⟨fun σ => act x σ T.val - T.val, coboundary_mem x T.val T.property⟩
  map_zero' := by
    apply Subtype.ext
    funext σ
    change act x σ 0 - 0 = 0
    rw [map_zero, sub_zero]
  map_add' := by
    intro P Q
    apply Subtype.ext
    funext σ
    change act x σ (P.val + Q.val) - (P.val + Q.val) =
      (act x σ P.val - P.val) + (act x σ Q.val - Q.val)
    rw [map_add, sub_add_sub_comm]

/-- The cohomological two-Selmer group on a nonsingular label. -/
abbrev Sel₂ (x : Label) := (everywhere x) ⧸ (coboundary x).range

/-- Equality of classes means exactly a single global two-torsion
coboundary relates their representatives. -/
theorem same_class_iff (x : Label) (f g : everywhere x) :
    (QuotientAddGroup.mk f : Sel₂ x) = QuotientAddGroup.mk g ↔
      ∃ T : Points x K, T + T = 0 ∧
        ∀ σ : G, g.val σ - f.val σ = act x σ T - T := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T.val,T.property, fun σ => ?_⟩
    have he := congrArg (fun z : everywhere x => z.val σ) h
    change act x σ T.val - T.val = -f.val σ + g.val σ at he
    rw [he,sub_eq_add_neg,add_comm]
  · rintro ⟨T,hT,he⟩
    refine ⟨⟨T,hT⟩,?_⟩
    apply Subtype.ext
    funext σ
    change act x σ T - T = -f.val σ + g.val σ
    rw [← he,sub_eq_add_neg,add_comm]

theorem killed_by_two (x : Label) (z : Sel₂ x) : z + z = 0 := by
  obtain ⟨f,rfl⟩ := (QuotientAddGroup.mk'_surjective (coboundary x).range) z
  have hc := (AddSubgroup.mem_inf.mp (AddSubgroup.mem_inf.mp f.property).1).1
  have hf : f + f = 0 := by
    apply Subtype.ext
    funext σ
    exact hc.2.1 σ
  rw [← map_add, hf, map_zero]

def order (x : Label) : ℕ := Nat.card (Sel₂ x)

end TwoMarked.Selmer

#print axioms TwoMarked.Selmer.restrict_mul
#print axioms TwoMarked.Selmer.equivariant
#print axioms TwoMarked.Selmer.coboundary_mem
#print axioms TwoMarked.Selmer.same_class_iff
#print axioms TwoMarked.Selmer.killed_by_two
