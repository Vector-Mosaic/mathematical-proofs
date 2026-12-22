import IncidenceAccidentalHeight

/-! One fixed integral system tests for a singular flag different from
a specified tuple of lines. Its parameters are the sixteen coefficients
and the eight entries of an integral flag. The equations include one
linear combination of all four wedges to handle every possible slot. -/
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace TwoMarked.Incidence.Accidental
open Flags Transference

abbrev Slot := Fin 4 × Fin 2
abbrev Param := Fin 16 ⊕ Slot
abbrev Unknown := Slot ⊕ Slot ⊕ Fin 4
abbrev Test := Slot ⊕ Fin 4 ⊕ Unit
abbrev System := MvPolynomial (Param ⊕ Unknown) ℤ

def parameters (B : Tensor) (v : Inputs) : Param → ℤ :=
  Sum.elim B (fun s => v s.1 s.2)

def lines {K : Type} (x : Unknown → K) (i : Fin 4) (j : Fin 2) := x (.inl (i,j))

def variableLine (i : Fin 4) (j : Fin 2) : System := X (.inr (.inl (i,j)))
def givenLine (i : Fin 4) (j : Fin 2) : System := X (.inl (.inr (i,j)))

def contraction (i : Fin 4) (j : Fin 2) : System :=
  ∑ a : Fin 4 → Fin 2, X (.inl (.inl (index a))) *
    ∏ k, if k = i then (if a k = j then 1 else 0) else variableLine k (a k)

def liveLine (i : Fin 4) : System :=
  (∑ j, variableLine i j * X (.inr (.inr (.inl (i,j))))) - 1

def different : System :=
  (∑ i, (givenLine i 0 * variableLine i 1 - givenLine i 1 * variableLine i 0) *
       X (.inr (.inr (.inr i)))) - 1

def test : Test → System :=
  Sum.elim (fun s => contraction s.1 s.2) (Sum.elim liveLine (fun _ => different))

def system : Finset System := univ.image test

variable {K : Type} [Field K] (B : Tensor) (v : Inputs) (x : Unknown → K)

def solution : Prop :=
  ∀ F ∈ system, aeval (Sum.elim (fun i => (parameters B v i : K)) x) F = 0

theorem solution_iff :
    solution B v x ↔
    (∀ i j, (∑ a : Fin 4 → Fin 2, (B (index a) : K) *
      ∏ k, if k = i then (if a k = j then 1 else 0) else lines x k (a k)) = 0) ∧
    (∀ i, (∑ j, lines x i j * x (.inr (.inl (i,j)))) = 1) ∧
    (∑ i, ((v i 0 : K) * lines x i 1 - (v i 1 : K) * lines x i 0) * x (.inr (.inr i))) = 1 := by
  simp only [solution,system,Finset.forall_mem_image,mem_univ,Sum.forall,Prod.forall,
    test,Sum.elim_inl,Sum.elim_inr,contraction,liveLine,different,variableLine,givenLine,
    map_sub,map_sum,map_prod,map_mul,map_one,map_zero,aeval_X,apply_ite,parameters,lines,
    sub_eq_zero,forall_const]

lemma certificate {ι : Type} [Fintype ι] (f : ι → K) :
    (∃ g : ι → K, (∑ i, f i * g i) = 1) ↔ ¬∀ i, f i = 0 := by
  constructor
  · rintro ⟨g,hg⟩ h
    simp [h] at hg
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨fun j => if i = j then (f i)⁻¹ else 0, by simp [mul_ite,hi]⟩

theorem parameters_size {T : ℝ} (ht : 2 ≤ T)
    (hb : B ∈ cube 16 ⌊T^((1:ℝ)/3+1/35976)⌋₊)
    (hv : ∀ i, v i ≠ 0) (hh : flagHeight v < T^((196:ℝ)/100)) :
    ∀ i, |(parameters B v i : ℝ)| ≤ T^2 := by
  rintro (i|⟨i,j⟩)
  · exact cube_bound ht hb i
  · apply (parameter_bound hv i j).trans (hh.le.trans _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end TwoMarked.Incidence.Accidental
