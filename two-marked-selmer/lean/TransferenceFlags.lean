import Transference
import Mathlib.Data.ZMod.Basic

/-!
# The two integral hypercube congruence lattices

Each point of the fourfold projective line is represented using the
charts (1,a) and (0,1). The formulas below only require p nonzero,
and are applied to primes. The value and four derivatives are
simultaneously surjective even before reduction, by a tensor product
of four unimodular coordinate changes.
-/

namespace TwoMarked.Flags

open Finset TwoMarked.Transference
open scoped Classical

variable {p : ℕ}

/-- Four labelled projective points in the two standard charts. -/
abbrev Flag (p : ℕ) := Fin 4 → Option (ZMod p)
abbrev Inputs := Fin 4 → Fin 2 → ℤ

noncomputable def index : (Fin 4 → Fin 2) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by simp)

def lift (ℓ : Flag p) : Inputs :=
  fun i => match ℓ i with
    | some a => ![1, (a.val : ℤ)]
    | none => ![0, 1]

def alt (ℓ : Flag p) : Inputs :=
  fun i => match ℓ i with
    | some _ => ![0, 1]
    | none => ![1, 0]

/-- Replace one direction by its chart tangent vector. -/
def tangent (ℓ : Flag p) (j : Fin 4) : Inputs :=
  Function.update (lift ℓ) j (alt ℓ j)

/-- Value of the multilinear form, with the sixteen coordinates
numbered using the same equivalence throughout. -/
noncomputable def eval (v : Vec 16) (x : Inputs) : ℤ :=
  ∑ a : Fin 4 → Fin 2, v (index a) * ∏ i, x i (a i)

@[simp] theorem eval_zero (x : Inputs) : eval 0 x = 0 := by
  simp [eval]

theorem eval_add (v w : Vec 16) (x : Inputs) :
    eval (v + w) x = eval v x + eval w x := by
  simp [eval, add_mul, sum_add_distrib]

/-- First-order jet at the flag with value modulus q and derivative modulus p. -/
noncomputable def jet (q : ℕ) (ℓ : Flag p) :
    Vec 16 →+ ZMod q × (Fin 4 → ZMod p) where
  toFun v := (↑(eval v (lift ℓ)), fun i => ↑(eval v (tangent ℓ i)))
  map_zero' := by ext <;> simp
  map_add' v w := by ext <;> simp [eval_add]

/-- The ordinary singular-point lattice. -/
noncomputable def A (ℓ : Flag p) : AddSubgroup (Vec 16) := (jet p ℓ).ker

/-- The extra value condition modulo the square of p. -/
noncomputable def L (ℓ : Flag p) : AddSubgroup (Vec 16) := (jet (p^2) ℓ).ker

theorem mem_jet {ℓ : Flag p} {v : Vec 16} {q : ℕ} :
    v ∈ (jet q ℓ).ker ↔
    (q : ℤ) ∣ eval v (lift ℓ) ∧ ∀ i, (p : ℤ) ∣ eval v (tangent ℓ i) := by
  rw [AddMonoidHom.mem_ker, Prod.ext_iff]
  simp [jet, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem mem_A {ℓ : Flag p} {v : Vec 16} :
    v ∈ A ℓ ↔
    (p : ℤ) ∣ eval v (lift ℓ) ∧ ∀ i, (p : ℤ) ∣ eval v (tangent ℓ i) := mem_jet

theorem mem_L {ℓ : Flag p} {v : Vec 16} :
    v ∈ L ℓ ↔
    (p : ℤ)^2 ∣ eval v (lift ℓ) ∧ ∀ i, (p : ℤ) ∣ eval v (tangent ℓ i) := by
  unfold L
  rw [mem_jet]
  simp

theorem L_le_A (ℓ : Flag p) : L ℓ ≤ A ℓ := by
  intro v hv
  obtain ⟨hv,hd⟩ := mem_L.mp hv
  exact mem_A.mpr ⟨dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hv, hd⟩

/-- The two rows dual to the chart columns lift and alt. -/
def row (ℓ : Flag p) (i : Fin 4) (b : Bool) : Fin 2 → ℤ :=
  match ℓ i, b with
  | some _, false => ![1, 0]
  | some a, true => ![-(a.val : ℤ), 1]
  | none, false => ![0, 1]
  | none, true => ![1, 0]

def columns (ℓ : Flag p) (J : Finset (Fin 4)) : Inputs :=
  fun i => if i ∈ J then alt ℓ i else lift ℓ i

noncomputable def coeff (ℓ : Flag p) (I : Finset (Fin 4)) : Vec 16 :=
  fun j => ∏ i, row ℓ i (decide (i ∈ I)) (index.symm j i)

theorem orthogonal (ℓ : Flag p) (I J : Finset (Fin 4)) (i : Fin 4) :
    (∑ j, row ℓ i (decide (i ∈ I)) j * columns ℓ J i j) =
      if (i ∈ I ↔ i ∈ J) then 1 else 0 := by
  rw [Fin.sum_univ_two]
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
    cases e : ℓ i <;> simp [columns, row, lift, alt, e, hi, hj]

theorem coeff_eval (ℓ : Flag p) (I J : Finset (Fin 4)) :
    eval (coeff ℓ I) (columns ℓ J) = if I = J then 1 else 0 := by
  simp only [eval, coeff, Equiv.symm_apply_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => row ℓ i (decide (i ∈ I)) j * columns ℓ J i j)]
  simp only [orthogonal]
  split_ifs with h
  · subst J
    simp
  · have hx : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
      by_contra! e
      exact h (Finset.ext e)
    obtain ⟨i,hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (by simp [hi])

@[simp] theorem columns_empty (ℓ : Flag p) : columns ℓ ∅ = lift ℓ := by
  funext i
  simp [columns]

@[simp] theorem columns_singleton (ℓ : Flag p) (j : Fin 4) :
    columns ℓ {j} = tangent ℓ j := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [columns, tangent]
  · simp [columns, tangent, hi]

theorem eval_mul (c : ℤ) (v : Vec 16) (x : Inputs) : eval (c • v) x = c * eval v x := by
  simp [eval, Finset.mul_sum, mul_assoc]

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → Vec 16) (x : Inputs) :
    eval (∑ i ∈ s, f i) x = ∑ i ∈ s, eval (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, eval_add, ih]

/-- Integral interpolation of the value and four chart derivatives. -/
noncomputable def interpolate (ℓ : Flag p) (a : ℤ) (b : Fin 4 → ℤ) : Vec 16 :=
  a • coeff ℓ ∅ + ∑ i, b i • coeff ℓ {i}

@[simp] theorem interpolate_value (ℓ : Flag p) (a : ℤ) (b : Fin 4 → ℤ) :
    eval (interpolate ℓ a b) (lift ℓ) = a := by
  rw [← columns_empty, interpolate, eval_add, eval_sum]
  simp only [eval_mul, coeff_eval]
  simp

@[simp] theorem interpolate_deriv (ℓ : Flag p) (a : ℤ) (b : Fin 4 → ℤ) (i : Fin 4) :
    eval (interpolate ℓ a b) (tangent ℓ i) = b i := by
  rw [← columns_singleton, interpolate, eval_add, eval_sum]
  simp only [eval_mul, coeff_eval]
  simp

theorem jet_surjective [NeZero p] (q : ℕ) [NeZero q] (ℓ : Flag p) :
    Function.Surjective (jet q ℓ) := by
  rintro ⟨a,b⟩
  refine ⟨interpolate ℓ a.val (fun i => (b i).val), ?_⟩
  apply Prod.ext
  · simp [jet]
  · funext i
    simp [jet]

theorem jet_index [NeZero p] (q : ℕ) [NeZero q] (ℓ : Flag p) :
    (jet q ℓ).ker.index = q * p^4 := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (jet_surjective q ℓ),
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem A_index [NeZero p] (ℓ : Flag p) : (A ℓ).index = p^5 := by
  rw [A, jet_index, show p^5 = p * p^4 by ring]

theorem L_index [NeZero p] (ℓ : Flag p) : (L ℓ).index = p^6 := by
  rw [L, jet_index, show p^6 = p^2 * p^4 by ring]

theorem card_flags [NeZero p] :
    Fintype.card (Flag p) = (p + 1)^4 := by
  simp [Flag, ZMod.card]

/-- The dyadic estimate for any collection of flags, hence in particular
for the balanced flags.  All counts are over the two actual kernels.
The remaining assumption hI is the bound for ordinary singular flags. -/
theorem dyadic_flags (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    {T U r I M : ℝ} (hP : ∀ p ∈ P, T ≤ p ∧ (p : ℝ) < 2 * T)
    (hM : 1 ≤ M) (hm : M ≤ T) (hr : 1 ≤ r) (hs : 2 * M * r ≤ U)
    (hI : (∑ p ∈ P, ∑ x ∈ X p, (N (A x) r : ℝ)) ≤ I * r^16) :
    M * (∑ p ∈ P, ∑ x ∈ X p, (N (L x) U : ℝ)) ≤
      2 * (7 : ℝ)^16 * (32 + I) * U^16 := by
  let e (p : ℕ) : Flag p ↪ (Σ p : ℕ, Flag p) := Function.Embedding.sigmaMk p
  let Y (p : ℕ) := (X p).map (e p)
  have hn (p : ℕ) (hp : p ∈ P) : NeZero p := by
    have h : 0 < (p : ℝ) := lt_of_lt_of_le (by linarith : 0 < T) (hP p hp).1
    exact ⟨(show 0 < p by exact_mod_cast h).ne'⟩
  have hf (p : ℕ) (hp : p ∈ P) : (Y p).card ≤ (p+1)^4 := by
    let _ := hn p hp
    rw [← card_flags (p := p)]
    unfold Y
    rw [card_map]
    exact card_le_univ _
  have hi (p : ℕ) (hp : p ∈ P) (x : Σ p : ℕ, Flag p) (hx : x ∈ Y p) :
      (L x.2).index = p^6 := by
    let _ := hn p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hx
    exact L_index x
  have h := dyadic_saving P Y (fun _ x => L x.2) (fun _ x => A x.2) (I := I)
    hP hf (fun _ _ x _ => L_le_A x.2) hi hM hm hr hs
  simp only [Y, sum_map] at h
  exact h hI

end TwoMarked.Flags

#print axioms TwoMarked.Flags.A_index
#print axioms TwoMarked.Flags.L_index
#print axioms TwoMarked.Flags.dyadic_flags
