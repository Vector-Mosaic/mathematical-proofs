import IncidenceDecomposablePolynomial
import Transference

/-!
# Integer rows orthogonal to a primitive normal

Projecting away a maximal coordinate gives a single congruence in
the remaining three coordinates. The finite-index packing argument
bounds its solution count uniformly in the shape of that lattice.
-/

namespace TwoMarked.Incidence.Decomposable

open Finset Bidegree Transference
open scoped Classical

variable {r e : ℕ} {n : Normal} {j : Fin 4}

def cut (n : Normal) (j : Fin 4) (e : ℕ) : Vec 3 →+ ZMod e where
  toFun v := ((∑ i, n (j.succAbove i) * v i : ℤ) : ZMod e)
  map_zero' := by simp
  map_add' := by intro v w; simp [mul_add,sum_add_distrib]

lemma cut_zero (he : (n j).natAbs = e) :
    (n j : ZMod e) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,←he,Int.natCast_natAbs,abs_dvd]

lemma cut_surjective (hn : Primitive n) (he : (n j).natAbs = e) :
    Function.Surjective (cut n j e) := by
  obtain ⟨a,ha⟩ := hn
  rw [Fin.sum_univ_succAbove _ j] at ha
  have h : ((∑ i, n (j.succAbove i)*a (j.succAbove i):ℤ):ZMod e) = 1 := by
    have h := congrArg (fun u : ℤ => (u:ZMod e)) ha
    simpa [cut_zero he] using h
  intro t
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective t
  refine ⟨fun i => a (j.succAbove i) * u,?_⟩
  change ((∑ i, n (j.succAbove i) * (a (j.succAbove i) * u) : ℤ):ZMod e) = _
  simp only [←mul_assoc,←sum_mul,Int.cast_mul,h,one_mul]

lemma cut_index (hn : Primitive n) (he : (n j).natAbs = e) :
    (cut n j e).ker.index = e := by
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (cut_surjective hn he)]
  simp

theorem packed_rows {d : ℕ} (L : AddSubgroup (Vec d)) [L.FiniteIndex] (r : ℕ) :
    (points L r).card * min L.index r ≤ (6*r+1)^d := by
  by_cases hc : ∀ v : Vec d, ∃ w ∈ cube d r, v - w ∈ L
  · calc
      _ ≤ L.index * (points L r).card := by rw [mul_comm];gcongr;exact min_le_left _ _
      _ ≤ (4*r+1)^d := covering L hc
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  · have h₀ : (points L 0).card ≤ 1 := by
      have h : (points L 0).card ≤ (cube d 0).card := card_filter_le _ _
      simpa using h
    have hh := packing (L:=L) (A:=L) (r:=0) (m:=min L.index r) (U:=r)
      le_rfl hc (by simp) (by omega)
    simpa using hh.trans (Nat.mul_le_mul_right _ h₀)

def orthRows (r : ℕ) (n : Normal) : Finset Normal :=
  (cube 4 r).filter fun v => ∑ i, n i*v i = 0

lemma orth_row_mem {v : Normal} :
    v ∈ orthRows r n ↔ (∀ i, |v i| ≤ (r:ℤ)) ∧ ∑ i, n i*v i = 0 := by
  simp [orthRows,mem_cube,abs_le]

theorem orth_rows_bound (r : ℕ) (hn : Primitive n) (hj : n j ≠ 0) (he : (n j).natAbs = e) :
    (orthRows r n).card * min e r ≤ (6*r+1)^3 := by
  let : NeZero e := ⟨by rw [← he]; exact (Int.natAbs_pos.mpr hj).ne'⟩
  have h : (orthRows r n).card ≤ (points (cut n j e).ker r).card := by
    apply card_le_card_of_injOn (fun v => v ∘ j.succAbove)
    · intro v hv
      obtain ⟨hb,hh⟩ := orth_row_mem.mp hv
      refine mem_points.mpr ⟨mem_cube.mpr fun i => abs_le.mp (hb _),?_⟩
      rw [Fin.sum_univ_succAbove _ j] at hh
      rw [AddMonoidHom.mem_ker]
      change ((∑ i, n (j.succAbove i)*v (j.succAbove i):ℤ):ZMod e) = 0
      simpa [cut_zero he] using congrArg (fun u : ℤ => (u:ZMod e)) hh
    · intro v hv w hw h
      have h₁ := (orth_row_mem.mp hv).2
      have h₂ := (orth_row_mem.mp hw).2
      rw [Fin.sum_univ_succAbove _ j] at h₁ h₂
      funext i
      by_cases hi : i = j
      · subst i
        apply mul_left_cancel₀ hj
        have hh : (∑ a, n (j.succAbove a) * v (j.succAbove a)) =
            ∑ a, n (j.succAbove a) * w (j.succAbove a) :=
          sum_congr rfl fun a _ => congrArg (n (j.succAbove a) * ·) (congrFun h a)
        rw [hh] at h₁
        exact add_right_cancel (h₁.trans h₂.symm)
      · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hi
        exact congrFun h u
  rw [←cut_index hn he]
  exact (Nat.mul_le_mul_right _ h).trans (packed_rows _ _)

end TwoMarked.Incidence.Decomposable

#print axioms TwoMarked.Incidence.Decomposable.orth_rows_bound
