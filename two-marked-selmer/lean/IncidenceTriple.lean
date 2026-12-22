import IncidenceTripleExpand

/-!
# A uniform twelve-parameter cover of the opposite triple locus

Keep the six slopes in slots 1 through 3 and the six edge coordinates.
The first pair of lines is fixed by rebasing on the singular pencil.
All denominators have been absorbed in the edge coordinates, so the
same integral polynomial maps work over every prime field.
-/

namespace TwoMarked.Incidence

open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.GeometricSieve
open Chart
open scoped Classical
noncomputable section

namespace Chart.Triple

abbrev Ix := Fin 3 ⊕ Fin 3 ⊕ Edge
def code : Ix ≃ Fin 12 := Fintype.equivFinOfCardEq (by simp [Ix, card_edge])
abbrev Poly := MvPolynomial (Fin 12) ℤ
def var (i : Ix) : Poly := MvPolynomial.X (code i)
def slopeVar (f : Fin 3 → Ix) (i : Fin 4) : Poly :=
  if h : i = 0 then 0 else var (f (i.pred h))

def entry {K : Type} [CommRing K] (e : Fin 2) (t : K) (j : Fin 2) : K :=
  if e = 0 then (if j = 0 then 1 else t) else (if j = 0 then 0 else 1)

def mapOf (o : Corner × Corner) (n : Fin 16) : Poly :=
  ∑ b : Edge, (∏ i, dual (entry (o.1 i) (slopeVar Sum.inl i))
    (entry (o.2 i) (slopeVar (Sum.inr ∘ Sum.inl) i)) (index.symm n i) (b.val i)) *
      var (Sum.inr (Sum.inr b))

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x y : Flag p}

def params (B : Tensor) (x y : Flag p) (i : Fin 12) : ZMod p :=
  Sum.elim (fun j => slope (x j.succ))
    (Sum.elim (fun j => slope (y j.succ)) (fun b =>
      value B (face x y b.val) / ∏ k, det (x k) (y k))) (code.symm i)

open MvPolynomial (aeval)

private theorem map_var (B : Tensor) (x y : Flag p) (i : Ix) :
    aeval (params B x y) (var i) =
      Sum.elim (fun j => slope (x j.succ)) (Sum.elim (fun j => slope (y j.succ))
        (fun b => value B (face x y b.val) / ∏ k, det (x k) (y k))) i := by
  simp [var, params]

private theorem map_slot (u : Fin 12 → ZMod p) (x : Flag p) (f : Fin 3 → Ix)
    (h : ∀ i, aeval u (var (f i)) = slope (x i.succ)) (h₀ : slope (x 0) = 0)
    (i : Fin 4) :
    (fun j => aeval u (entry (orient (x i)) (slopeVar f i) j)) = vec (x i) := by
  have hm : aeval u (slopeVar f i) = slope (x i) := by
    unfold slopeVar
    split
    · subst i
      rw [map_zero, h₀]
    · rw [h, Fin.succ_pred]
  funext j
  unfold entry
  simp only [apply_ite (aeval u), map_zero, map_one, hm]
  cases x i <;> fin_cases j <;> simp [vec, line, slope, orient]

private theorem map_dual (u : Fin 12 → ZMod p) (X Y : Fin 2 → Poly) (a b : Fin 2) :
    aeval u (dual X Y a b) =
      dual (fun i => aeval u (X i)) (fun i => aeval u (Y i)) a b := by
  simp only [dual, apply_ite (aeval u), map_neg]

theorem realize_pair (hx : B ∈ A x) (hy : B ∈ A y) (hxy : ∀ i, x i ≠ y i)
    (hx₀ : x 0 = point 0) (hy₀ : y 0 = point 1) :
    onChart (mapOf (orient ∘ x, orient ∘ y)) 1 B p := by
  have hl := map_slot (params B x y) x Sum.inl
    (fun j => by rw [map_var]; rfl) (by rw [hx₀]; simp [point, slope])
  have hr := map_slot (params B x y) y (Sum.inr ∘ Sum.inl)
    (fun j => by rw [map_var]; rfl) (by rw [hy₀]; simp [point, slope])
  refine ⟨ZMod p, inferInstance, inferInstance, params B x y, by simp, fun n => ?_⟩
  rw [map_one, mul_one]
  have he := expand_edges hx hy hxy (index.symm n)
  rw [index.apply_symm_apply] at he
  rw [← he, mapOf, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul, map_prod, map_var]
  apply congrArg (· * (value B (face x y b.val) / ∏ i, det (x i) (y i)))
  unfold adj
  refine prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, map_dual, hl, hr]

end Chart.Triple

/-- A finite collection of integral twelve-dimensional polynomial charts
covers the reductions singular at three pairwise opposite flags. -/
theorem triple_chart :
    ∃ (J : Type) (_ : Fintype J) (maps : J → Fin 16 → MvPolynomial (Fin 12) ℤ),
      ∀ {p : ℕ} [Fact p.Prime] {B : Tensor} {x y z : Flag p},
        B ∈ A x → B ∈ A y → B ∈ A z →
        (∀ i, x i ≠ y i) → (∀ i, x i ≠ z i) → (∀ i, y i ≠ z i) →
        ∃ j, onChart (maps j) 1 B p := by
  refine ⟨Triple.Corner × Triple.Corner, inferInstance, Triple.mapOf, ?_⟩
  intro p hp B x y z hx hy hz hxy hxz hyz
  obtain ⟨v, w, hv₀, hw₀, hv, hw, hvw⟩ := Triple.rebase hx hy hz hxy hxz hyz
  exact ⟨_, Triple.realize_pair hv hw hvw hv₀ hw₀⟩

end
end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.triple_chart
