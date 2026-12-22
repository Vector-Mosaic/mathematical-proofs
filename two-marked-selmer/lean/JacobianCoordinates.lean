import JacobianParameter
import JacobianIntegral

/-! # Separation of the four group coordinates from the four labels -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian

abbrev Z (K : Type) := Fin 4 → Fin 3 → K
variable {K : Type}

def join (u : Z K) (a : Y K) : V K
  | .inl (i,j) => u j i
  | .inr i => a i

@[simp] theorem y_join (u : Z K) (a : Y K) : y (join u a) = a := rfl
@[simp] theorem z_join (u : Z K) (a : Y K) : z (join u a) = u := rfl
@[simp] theorem join_zy (x : V K) : join (z x) (y x) = x := by
  funext i
  cases i <;> rfl

variable [MeasurableSpace K]

def coordinates : V K ≃ᵐ Z K × Y K where
  toFun x := (z x,y x)
  invFun u := join u.1 u.2
  left_inv x := join_zy x
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun x : V K => (z x,y x))
    unfold z y
    fun_prop
  measurable_invFun := by
    apply Measurable.of_eval
    rintro (⟨i,j⟩|i)
    · exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst)
    · exact (measurable_pi_apply i).comp measurable_snd

@[simp] theorem coordinates_apply (x : V K) : coordinates x = (z x,y x) := rfl
@[simp] theorem coordinates_symm (u : Z K × Y K) : coordinates.symm u = join u.1 u.2 := rfl

variable (μ : Measure K) [SigmaFinite μ]

abbrev coordMeasure (I : Type) [Fintype I] := Measure.pi (fun _ : I => μ)
abbrev parameters := Measure.pi (fun _ : Fin 4 => coordMeasure μ (Fin 3))

theorem coordinates_inverse :
    MeasurePreserving (coordinates (K := K)).symm
      ((parameters μ).prod (coordMeasure μ (Fin 4))) (coordMeasure μ Col) := by
  refine ⟨coordinates.symm.measurable, Eq.symm (Measure.pi_eq ?_)⟩
  intro s _
  let A (j : Fin 4) := Set.pi univ (fun i => s (.inl (i,j)))
  let B := Set.pi univ (fun i => s (.inr i))
  have h : coordinates.symm ⁻¹' (Set.pi univ s) = (Set.pi univ A) ×ˢ B := by
    ext ⟨u,a⟩
    simp [Set.mem_pi,A,B,Sum.forall,Prod.forall,join]
    exact fun _ => forall_comm
  rw [coordinates.symm.measurableEmbedding.map_apply,h,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [coordMeasure,A,Measure.pi_pi]
  rw [Finset.prod_comm]

theorem coordinates_preserving :
    MeasurePreserving (coordinates (K := K)) (coordMeasure μ Col)
      ((parameters μ).prod (coordMeasure μ (Fin 4))) :=
  (coordinates_inverse μ).symm

theorem real_coordinates : MeasurePreserving (coordinates (K := ℝ)) volume volume :=
  coordinates_preserving (volume : Measure ℝ)

def source (U : Set (Z K)) (A : Set (Y K)) :=
  {v : V K | z v ∈ U ∧ y v ∈ A}

theorem source_measurable {U : Set (Z K)} {A : Set (Y K)}
    (hu : MeasurableSet U) (ha : MeasurableSet A) :
    MeasurableSet (source U A) := coordinates.measurable (hu.prod ha)

theorem source_measure {U : Set (Z K)} {A : Set (Y K)}
    (hu : MeasurableSet U) (ha : MeasurableSet A) :
    coordMeasure μ Col (source U A) = parameters μ U * coordMeasure μ (Fin 4) A := by
  rw [← Measure.prod_prod]
  exact (coordinates_preserving μ).measure_preimage (hu.prod ha).nullMeasurableSet

end TwoMarked.Jacobian
