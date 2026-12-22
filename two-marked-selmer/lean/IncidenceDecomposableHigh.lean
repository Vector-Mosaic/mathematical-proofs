import IncidenceDecomposableRows

/-!
# Rank three with a decomposable kernel

For a short primitive kernel vector, count all four rows in its
orthogonal lattice. For a long vector, first impose the cofactor
quadric on the three independent rows, then use the lattice estimate
only for the fourth. The transition occurs at sup norm r.
-/

namespace TwoMarked.Incidence.Decomposable

open Matrix Finset Bidegree Transference
open scoped Classical

variable {K : Type} [Field K] [CharZero K]
variable {r e : ℕ} {A : Mat} {n : Normal}

def ShortAt (e : ℕ) (A : Mat) (n : Normal) : Prop :=
  Primitive n ∧ (∃ j, n j ≠ 0 ∧ (n j).natAbs = e) ∧ Kills n Aᵀ

def Short (r : ℕ) (A : Mat) : Prop :=
  ∃ e ∈ Icc 1 r, ∃ n ∈ cube 4 e, ShortAt e A n

def LongAt (r : ℕ) (A : Mat) (j : Fin 4) : Prop :=
  ∃ n : Normal, Primitive n ∧ (∃ k, n k ≠ 0 ∧ r ≤ (n k).natAbs) ∧
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i, A.adjugate i j = d*n i

lemma short_or_long (h : Decomposable K A) (ha : ¬ Low A) :
    Short r A ∨ ∃ j, LongAt r A j := by
  obtain ⟨n,hn,⟨j,d,hd,he⟩,hk⟩ := normal_of_high h ha
  obtain ⟨k,hk₀,hmax⟩ := exists_large (primitive_ne hn)
  rcases le_total (n k).natAbs r with h₁ | h₁
  · refine Or.inl ⟨_,mem_Icc.mpr ⟨Int.natAbs_pos.mpr hk₀,h₁⟩,n,
      mem_cube.mpr ?_,hn,⟨k,hk₀,rfl⟩,hk⟩
    intro i
    rw [Int.natCast_natAbs]
    exact abs_le.mp (hmax i)
  · exact Or.inr ⟨j,n,hn,⟨k,hk₀,h₁⟩,d,hd,he⟩

lemma orth_rows_scaled (hr : 1 ≤ r) (hn : Primitive n) {j : Fin 4}
    (hj : n j ≠ 0) (he : (n j).natAbs = e) :
    (orthRows r n).card * min e r ≤ 343*r^3 := by
  calc
    _ ≤ (6*r+1)^3 := orth_rows_bound r hn hj he
    _ ≤ (7*r)^3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

theorem short_at_count (hr : 1 ≤ r) (he : 1 ≤ e) (her : e ≤ r)
    (S : Finset Mat) (hS : ∀ A ∈ S, rowHeight A r ∧ ShortAt e A n) :
    S.card ≤ (343*r^3/e)^4 := by
  obtain h₀ | ⟨A,hA⟩ := S.eq_empty_or_nonempty
  · simp [h₀]
  obtain ⟨hn,⟨j,hj,hje⟩,_⟩ := (hS A hA).2
  have h : (orthRows r n).card ≤ 343*r^3/e := by
    rw [Nat.le_div_iff_mul_le he]
    simpa [min_eq_left her] using orth_rows_scaled hr hn hj hje
  let F := Fintype.piFinset fun _ : Fin 4 => orthRows r n
  have h₁ : S.card ≤ F.card := by
    apply card_le_card_of_injOn (fun A => fun i => A i)
    · intro B hB
      obtain ⟨hb,_,_,hk⟩ := hS B hB
      exact Fintype.mem_piFinset.mpr fun i => orth_row_mem.mpr ⟨hb i,hk i⟩
    · intro B _ C _ heq
      exact Matrix.ext fun i j => congrFun (congrFun heq i) j
  refine h₁.trans ?_
  simpa [F,Fintype.card_piFinset] using Nat.pow_le_pow_left h 4

theorem short_count (hr : 1 ≤ r) (S : Finset Mat)
    (hS : ∀ A ∈ S, rowHeight A r ∧ Short r A) :
    S.card ≤ (343*3)^4 * r^13 := by
  calc
    _ ≤ ((343*3)^4*r^12) * (Icc 1 r).card := by
      apply witness_count S (Icc 1 r) (fun A e => ∃ n ∈ cube 4 e, ShortAt e A n) _
        (fun A hA => (hS A hA).2)
      intro e he T hT
      obtain ⟨he,her⟩ := mem_Icc.mp he
      calc
        _ ≤ (343*r^3/e)^4 * (cube 4 e).card := by
          apply witness_count T (cube 4 e) (ShortAt e) _ (fun A hA => (hT A hA).2)
          intro n _ U hU
          exact short_at_count hr he her U fun A hA =>
            ⟨(hS A (hT A (hU A hA).1).1).1,(hU A hA).2⟩
        _ ≤ (343*r^3/e)^4 * (3*e)^4 := by
          rw [card_cube]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (343*r^3/e*e*3)^4 := by rw [←mul_pow];ring
        _ ≤ (343*r^3*3)^4 := Nat.pow_le_pow_left
          (Nat.mul_le_mul_right 3 (Nat.div_mul_le_self _ _)) _
        _ = _ := by ring
    _ = _ := by rw [Nat.card_Icc,Nat.add_sub_cancel];ring

lemma long_fibre (hr : 1 ≤ r) (j : Fin 4) (S : Finset Mat) (c : Fin 12 → ℤ)
    (hS : ∀ A ∈ S, rowHeight A r ∧ Decomposable K A ∧ LongAt r A j ∧ rowCode j A = c) :
    S.card ≤ 343*r^2 := by
  obtain h₀ | ⟨A,hA⟩ := S.eq_empty_or_nonempty
  · simp [h₀]
  obtain ⟨_,_,⟨n,hn,⟨k,hk,hrk⟩,d,hd,hnd⟩,hc⟩ := hS A hA
  have h : (orthRows r n).card * r ≤ 343*r^3 := by
    simpa [min_eq_right hrk] using orth_rows_scaled hr hn hk rfl
  have ht : (orthRows r n).card ≤ 343*r^2 := by
    rw [pow_succ r 2,← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h hr
  refine le_trans ?_ ht
  apply card_le_card_of_injOn (fun B => B j)
  · intro B hB
    obtain ⟨hb,hs,_,hc'⟩ := hS B hB
    apply orth_row_mem.mpr
    refine ⟨hb j,?_⟩
    apply mul_left_cancel₀ hd
    rw [mul_zero,mul_sum,← singular hs,Matrix.det_eq_sum_mul_adjugate_row B j]
    apply sum_congr rfl
    intro i _
    rw [code_eq_adj (hc'.trans hc.symm) i,hnd]
    ring
  · intro B hB C hC heq
    have h := (hS B hB).2.2.2.trans (hS C hC).2.2.2.symm
    ext i u
    by_cases hi : i = j
    · subst i;exact congrFun heq u
    · exact congrFun (code_eq_rows h hi) u

theorem long_count (hr : 1 ≤ r) (S : Finset Mat)
    (hS : ∀ A ∈ S, rowHeight A r ∧ Decomposable K A ∧ ∃ j, LongAt r A j) :
    S.card ≤ (4*343*testPoly.totalDegree*3^11)*r^13 := by
  calc
    _ ≤ (343*r^2 * (testPoly.totalDegree*(2*r+1)^11)) * (univ : Finset (Fin 4)).card := by
      apply witness_count S univ (LongAt r) _
      · intro A hA
        obtain ⟨j,hj⟩ := (hS A hA).2.2
        exact ⟨j,mem_univ _,hj⟩
      intro j _ T hT
      have hh : ∀ A ∈ T, rowHeight A r ∧ Decomposable K A := by
        intro A hA
        obtain ⟨hb,hd,_⟩ := hS A (hT A hA).1
        exact ⟨hb,hd⟩
      refine le_trans ?_ (Nat.mul_le_mul_left _ (test_count j T hh))
      apply card_le_mul_card_image
      intro c _
      apply long_fibre (K:=K) hr j _ c
      intro A hA
      obtain ⟨hA,hc⟩ := mem_filter.mp hA
      exact ⟨(hh A hA).1,(hh A hA).2,(hT A hA).2,hc⟩
    _ ≤ (343*r^2 * (testPoly.totalDegree*(3*r)^11))*4 := by
      rw [card_univ,Fintype.card_fin]
      gcongr
      omega
    _ = _ := by ring

end TwoMarked.Incidence.Decomposable

#print axioms TwoMarked.Incidence.Decomposable.long_count
#print axioms TwoMarked.Incidence.Decomposable.short_count
