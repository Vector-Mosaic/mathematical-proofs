import IncidenceGeometricExpansion

/-! The reciprocal quadratic and its first derivatives. Translating
the four completions adds the matrix times the shift to n, and the
constant term changes by the indicated quadratic polynomial. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset Matrix
open scoped Classical
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {B : Fin 16 → R} {v : Frame K}

theorem Singular.coeff_small (h : Singular B v) (w : Frame K)
    (I : Finset (Fin 4)) (hi : I.card ≤ 1) : coeff B v w I = 0 := by
  rcases (Nat.eq_zero_or_pos I.card) with hz | hp
  · rw [card_eq_zero.mp hz,coeff_empty,h.value_eq_zero]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hi hp)
  exact h.coeff_singleton w i

theorem Singular.M_shift (h : Singular B v) (w : Frame K) (s : Fin 4 → K) :
    M B v (shift v w s) = M B v w := by
  ext i j
  by_cases he : i = j
  · simp [he]
  simp only [M,Matrix.of_apply,ite_eq_right he,coeff_shift]
  let I := ({i,j} : Finset (Fin 4))ᶜ
  have hi : I.card = 2 := by rw [show I = _ from rfl,card_compl,card_pair he]; rfl
  rw [sum_eq_single_of_mem I (mem_powerset.mpr (Subset.refl _))]
  · simp [I]
  intro J hJ hne
  have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hJ,hne⟩)
  rw [h.coeff_small w J (by omega),zero_mul]

variable (B v)
theorem coeff_shift_single (w : Frame K) (i : Fin 4) (c : K) (I : Finset (Fin 4)) :
    coeff B v (shift v w (Pi.single i c)) I =
      coeff B v w I + if i ∈ I then c * coeff B v w (I.erase i) else 0 := by
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]
    have hx : select v (shift v w (Pi.single i c)) I =
        Function.update (select v w I) i (fun j => w i j + c*v i j) := by
      funext k l
      by_cases hk : k = i <;> simp [hk,select,shift,hi,ite_apply]
    have hy : select v w (I.erase i) = Function.update (select v w I) i (v i) := by
      funext k
      by_cases hk : k = i <;> simp [hk,select]
    have hz : value B (select v w I) = value B (Function.update (select v w I) i (w i)) := by
      rw [show w i = select v w I i from (ite_eq_left hi).symm]
      simp
    unfold coeff
    rw [hx,hy,hz,value_update,value_update B _ i (w i),value_update B _ i (v i)]
    simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [ite_eq_right hi,add_zero]
  unfold coeff
  congr 1
  funext k l
  by_cases hk : k = i <;> simp [hk,select,shift,hi,ite_apply]

theorem n_shift_single (w : Frame K) (i : Fin 4) (c : K) :
    n B v (shift v w (Pi.single i c)) = n B v w + M B v w *ᵥ Pi.single i c := by
  funext j
  rw [Pi.add_apply,Matrix.mulVec,dotProduct_single]
  unfold n
  rw [coeff_shift_single]
  by_cases he : i = j
  · simp [he]
  have hw : (({j} : Finset (Fin 4))ᶜ.erase i) = ({j,i} : Finset (Fin 4))ᶜ := by
    ext k
    simp [and_comm]
  rw [ite_eq_left (show i ∈ ({j} : Finset (Fin 4))ᶜ by simp [he]),hw,mul_comm c]
  simp only [M,of_apply,ite_eq_right (Ne.symm he)]

theorem t_shift_single (w : Frame K) (i : Fin 4) (c : K) :
    t B v (shift v w (Pi.single i c)) = t B v w + c*n B v w i := by
  have hh : (univ : Finset (Fin 4)).erase i = {i}ᶜ := by ext; simp
  simpa only [t,n,coeff_univ,ite_eq_left (mem_univ i),hh] using
    coeff_shift_single B v w i c univ

variable {B v}

@[simp] theorem shift_zero (v w : Frame K) : shift v w 0 = w := by
  funext i j
  simp [shift]

theorem shift_add (v w : Frame K) (s u : Fin 4 → K) :
    shift v w (s+u) = shift v (shift v w s) u := by
  funext i j
  simp [shift,add_mul,add_assoc]

theorem vector_induction (s : Fin 4 → K) (P : (Fin 4 → K) → Prop)
    (h0 : P 0) (h : ∀ s i c, P s → P (s + Pi.single i c)) : P s := by
  suffices ∀ I : Finset (Fin 4), P (∑ i ∈ I, Pi.single i (s i)) by
    have hu : ∑ i, Pi.single i (s i) = s := by
      funext j
      rw [Finset.sum_apply,sum_pi_single]
      simp
    simpa only [hu] using this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa
  | insert i I hi ih =>
    rw [sum_insert hi,add_comm]
    exact h _ _ _ ih

theorem Singular.n_shift (h : Singular B v) (w : Frame K) (s : Fin 4 → K) :
    n B v (shift v w s) = n B v w + M B v w *ᵥ s := by
  induction s using vector_induction with
  | h0 => simp
  | h s i c ih =>
    rw [shift_add,n_shift_single,ih,h.M_shift,Matrix.mulVec_add,add_assoc]

theorem Singular.t_shift (h : Singular B v) (w : Frame K) (s : Fin 4 → K) :
    2 * t B v (shift v w s) =
      2*t B v w + 2 * dotProduct (n B v w) s + dotProduct s (M B v w *ᵥ s) := by
  induction s using vector_induction with
  | h0 => simp
  | h s i c ih =>
    have he : s ᵥ* M B v w = M B v w *ᵥ s := by
      simpa using Matrix.vecMul_transpose (M B v w) s
    have hi : (M B v w *ᵥ Pi.single i c) i = 0 := by
      rw [Matrix.mulVec,dotProduct_single,M_diag,zero_mul]
    rw [shift_add,t_shift_single,mul_add,ih,h.n_shift,Pi.add_apply,Matrix.mulVec_add,
      add_dotProduct,dotProduct_add,dotProduct_add,single_dotProduct,Pi.add_apply,hi,
      Matrix.dotProduct_mulVec s (M B v w) (Pi.single i c),he,
      dotProduct_single,dotProduct_single]
    ring
end TwoMarked.Incidence.Geometric
