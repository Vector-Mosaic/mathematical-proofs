import IncidenceRuling
import GeometricSieveCharts

/-! # Binary coordinate maps over the prime field -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.GeometricSieve
open scoped Classical
noncomputable section

abbrev Ix := Fin 3 ⊕ (Fin 2 × Fin 2 × Fin 2)
def code : Ix ≃ Fin 11 := Fintype.equivFinOfCardEq (by simp [Ix])
abbrev PolynomialMap := Fin 16 → MvPolynomial (Fin 11) ℤ
abbrev CastIndex := Fin 4 × Fin 4 × Fin 4 × Fin 4 × (Fin 4 → Fin 2)

def first {R : Type} [CommRing R] (e a : Fin 2) : R :=
  if a = e then 1 else 0

def second {R : Type} [CommRing R] (e a : Fin 2) (s : R) : R :=
  if a = e then -s else 1

variable {p : ℕ} [Fact p.Prime] {B : Tensor}

def orient (x : Pt p) : Fin 2 := match x with
  | some _ => 0
  | none => 1

def slope (x : Pt p) : ZMod p := x.getD 0
def complement (x : Pt p) : Pt p := match x with
  | some _ => none
  | none => some 0

theorem opposite (x : Pt p) : x ≠ complement x := by
  cases x <;> simp [complement]

theorem decompose (B : Tensor) (t : Flag p) (i : Fin 4) {a : Fin 2}
    (h : t i = point a) (x : Pt p) :
    value B t =
    first (orient x) a * value B (update t i x) +
    second (orient x) a (slope x) * value B (update t i (complement x)) := by
  have he := standard (B:=B) t i (t i)
  rw [update_eq_self,h] at he
  rw [he,standard t i x,standard t i (complement x)]
  cases x <;> fin_cases a <;>
    simp [line,point,first,second,slope,complement,orient]

def parameters (s : Fin 3 → ZMod p) (t : Fin 2 → Fin 2 → Fin 2 → ZMod p) :
    Fin 11 → ZMod p := fun i => Sum.elim s (fun z => t z.1 z.2.1 z.2.2) (code.symm i)

def variableAt (j : Ix) : MvPolynomial (Fin 11) ℤ := MvPolynomial.X (code j)

open MvPolynomial in
theorem read_scalar (s : Fin 3 → ZMod p) (t : Fin 2 → Fin 2 → Fin 2 → ZMod p)
    (j : Fin 3) : aeval (parameters s t) (variableAt (.inl j)) = s j := by
  simp [variableAt,parameters]

open MvPolynomial in
theorem read_array (s : Fin 3 → ZMod p) (t : Fin 2 → Fin 2 → Fin 2 → ZMod p)
    (i j k : Fin 2) : aeval (parameters s t) (variableAt (.inr (i,j,k))) = t i j k := by
  simp [variableAt,parameters]

open MvPolynomial in
theorem read_first (f : Fin 11 → ZMod p) (e a : Fin 2) :
    aeval f (first e a : MvPolynomial (Fin 11) ℤ) = first e a := by
  unfold first
  split <;> simp

open MvPolynomial in
theorem read_second (s : Fin 3 → ZMod p) (t : Fin 2 → Fin 2 → Fin 2 → ZMod p)
    (e a : Fin 2) (j : Fin 3) :
    aeval (parameters s t) (second e a (variableAt (.inl j))) = second e a (s j) := by
  unfold second
  split <;> simp [read_scalar]

end
end TwoMarked.Incidence.Chart
