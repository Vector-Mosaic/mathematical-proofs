import IncidenceDimension
import IncidenceGeometricMap

/-! # Transfer a singular frame and its two determinantal degeneracies

A normalized singular frame over each integer point need not be chosen
algebraically. Its coordinates define elements of the ultraproduct. The
multilinear equations and determinants pass through the evaluation maps
and the map to germs. The alternative charts of a normalized frame are
handled by the ultrafilter disjunction. -/

noncomputable section
open Filter
open scoped Classical
namespace TwoMarked.Incidence.Geometric
open Transference Dimension

namespace Transfer

section
variable {K D : Type} [CommRing K] [CommRing D]
variable (f : K →+* D) (B : Fin 16 → K) (v w : Frame K)

lemma value_fn : f (value B v) = value (f ∘ B) (map f v) := by
  simp [value,map,map_sum,map_prod]

lemma coeff_fn (I : Finset (Fin 4)) :
    f (coeff B v w I) = coeff (f ∘ B) (map f v) (map f w) I := by
  rw [coeff,coeff,value_fn]
  congr 1
  funext i j
  by_cases h : i ∈ I <;> simp [map,select,h]

lemma M_fn : f.mapMatrix (M B v w) = M (f ∘ B) (map f v) (map f w) := by
  ext i j
  by_cases h : i = j <;> simp [M,h,coeff_fn]

lemma border_fn : f.mapMatrix (border B v w) = border (f ∘ B) (map f v) (map f w) := by
  ext i j
  change f (border B v w i j) = _
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [border_last_last,border_last_last,map_mul,map_ofNat]
    exact congrArg ((2:D)*·) (value_fn f B w)
  · rw [border_last_cast,border_last_cast]
    exact coeff_fn f B v w _
  · rw [border_cast_last,border_cast_last]
    exact coeff_fn f B v w _
  · rw [border_cast_cast,border_cast_cast,← M_fn]; rfl

lemma cut_fn (i : Fin 4) (j : Fin 2) :
    f (value B (Function.update v i (unit j))) =
    value (f ∘ B) (Function.update (map f v) i (unit j)) := by rw [value_fn,map_update]

lemma det_fn : f (M B v w).det = (M (f ∘ B) (map f v) (map f w)).det := by
  rw [RingHom.map_det,M_fn]

lemma L_fn : f (L B v w) = L (f ∘ B) (map f v) (map f w) := by
  rw [L,L,RingHom.map_det,border_fn]

end
variable {K : Type} [Field K]

abbrev W (K : Type) := Vec 16 → K
def tensor (K : Type) [Field K] : Fin 16 → W K := fun i x => ↑(x i)
def lift (v : Vec 16 → Frame K) : Frame (W K) := fun i j x => v x i j
def atPoint (K : Type) [Field K] (x : Vec 16) : W K →+* K := Pi.evalRingHom _ x

lemma cast_value (x : Vec 16) (v : Frame K) :
    value (atPoint K x ∘ tensor K) v = value x v := by
  simp [value,tensor,atPoint]
lemma cast_coeff (x : Vec 16) (v w : Frame K) (I) :
    coeff (atPoint K x ∘ tensor K) v w I = coeff x v w I := cast_value _ _
lemma cast_M (x : Vec 16) (v w : Frame K) :
    M (atPoint K x ∘ tensor K) v w = M x v w := by
  ext i j
  simp only [M,Matrix.of_apply,cast_coeff]
lemma cast_L (x : Vec 16) (v w : Frame K) :
    L (atPoint K x ∘ tensor K) v w = L x v w := by
  apply congrArg Matrix.det
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [border_last_last,border_last_last,t,t,cast_value]
  · rw [border_last_cast,border_last_cast,n,n,cast_coeff]
  · rw [border_cast_last,border_cast_last,n,n,cast_coeff]
  · rw [border_cast_cast,border_cast_cast,cast_M]

variable {u : Ultrafilter (Vec 16)} {v w : Vec 16 → Frame K}

abbrev toUltra (K : Type) [Field K] (u : Ultrafilter (Vec 16)) :=
  Germ.coeRingHom (R:=K) (u : Filter (Vec 16))

lemma map_lift (x : Vec 16) (v : Vec 16 → Frame K) :
    map (atPoint K x) (lift v) = v x := rfl

lemma zero (F : W K) (h : ∀ᶠ x in (u : Filter (Vec 16)), atPoint K x F = 0) :
    toUltra K u F = 0 := by
  rw [← map_zero (toUltra K u)]
  exact Germ.coe_eq.mpr h

lemma normalized (h : ∀ᶠ x in (u : Filter (Vec 16)), Normal (v x) (w x)) :
    Normal (map (toUltra K u) (lift v)) (map (toUltra K u) (lift w)) := by
  have ha {f : Vec 16 → Frame K} {i : Fin 4} {j : Fin 2}
      (hf : ∀ᶠ x in (u : Filter (Vec 16)), f x i j = 1) :
      map (toUltra K u) (lift f) i j = 1 := by
    rw [← map_one (toUltra K u)]
    exact Germ.coe_eq.mpr hf
  intro i
  rcases Ultrafilter.eventually_or.mp (h.mono (fun x hx => hx i)) with h₁ | h₂
  · refine Or.inl ⟨ha (h₁.mono (fun _ hz => hz.1)),?_⟩
    funext j
    fin_cases j
    · exact zero _ (h₁.mono fun _ hx => congrFun hx.2 0)
    · exact ha (h₁.mono fun _ hx => congrFun hx.2 1)
  · refine Or.inr ⟨?_,?_⟩
    · funext j
      fin_cases j
      · exact zero _ (h₂.mono fun _ hx => congrFun hx.1 0)
      · exact ha (h₂.mono fun _ hx => congrFun hx.1 1)
    · funext j
      fin_cases j
      · exact ha (h₂.mono fun _ hx => congrFun hx.2 0)
      · exact zero _ (h₂.mono fun _ hx => congrFun hx.2 1)

lemma equations
    (h : ∀ᶠ x in (u : Filter (Vec 16)),
      Singular x (v x) ∧ Normal (v x) (w x) ∧ (M x (v x) (w x)).det = 0 ∧ L x (v x) (w x) = 0) :
    ∃ a b : Frame (Ultra u K), Singular (Dimension.point K u) a ∧ Normal a b ∧
      (M (Dimension.point K u) a b).det = 0 ∧ L (Dimension.point K u) a b = 0 := by
  have hn := normalized (h.mono (fun _ hx => hx.2.1))
  have he : Dimension.point K u = (toUltra K u) ∘ tensor K := rfl
  rw [he]
  refine ⟨_,_,⟨?_,?_⟩,hn,?_,?_⟩
  · intro i hi
    rcases hn i with h₁|h₂
    · have := h₁.1
      rw [hi] at this
      exact zero_ne_one this
    · exact zero_ne_one (congrFun (hi.symm.trans h₂.1) 1)
  · intro i j
    rw [← cut_fn]
    apply zero
    filter_upwards [h] with x hx
    rw [cut_fn,map_lift,cast_value]
    exact hx.1.2 i j
  · rw [← det_fn]
    apply zero
    filter_upwards [h] with x hx
    rw [det_fn,map_lift,map_lift,cast_M]
    exact hx.2.2.1
  · rw [← L_fn]
    apply zero
    filter_upwards [h] with x hx
    rw [L_fn,map_lift,map_lift,cast_L]
    exact hx.2.2.2

end Transfer

def degenerateSet (K : Type) [Field K] : Set (Vec 16) :=
  {x | ∃ v w : Frame K, Singular x v ∧ Normal v w ∧ (M x v w).det = 0 ∧ L x v w = 0}

theorem degenerate_count_of_trdeg (K : Type) [Field K] [CharZero K]
    (h : ∀ {D : Type} [Field D] [CharZero D] {B : Fin 16 → D} {v w : Frame D},
      Singular B v → Normal v w → (M B v w).det = 0 → L B v w = 0 →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range B)) ≤ 13) :
    ∃ C : ℕ, ∀ r, ((cube 16 r).filter (· ∈ degenerateSet K)).card ≤ C * (r+1)^13 := by
  change Dimension.Small 13 (degenerateSet K)
  apply small_of_trdeg (k:=3) K
  intro u hu
  have hex (x : Vec 16) (hx : x ∈ degenerateSet K) :
      ∃ v w : Frame K, Singular x v ∧ Normal v w ∧ (M x v w).det = 0 ∧ L x v w = 0 := hx
  choose! v w hvw using hex
  obtain ⟨v',w',hs,hn,hd,hL⟩ := Transfer.equations (hu.mono hvw)
  exact h hs hn hd hL

end TwoMarked.Incidence.Geometric

#print axioms TwoMarked.Incidence.Geometric.degenerate_count_of_trdeg
