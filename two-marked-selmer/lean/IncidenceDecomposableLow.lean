import IncidenceDecomposableRows

/-!
# Matrices of rank at most two in a box

Two rows and two columns record twelve entries. A nonsingular pivot
makes these sufficient for reconstruction. If all second minors vanish,
we require the first pivot entry to detect a nonzero matrix instead.
-/

namespace TwoMarked.Incidence.Decomposable

open Matrix Finset Bidegree Transference

variable {r : ℕ} {A B : Mat}

abbrev Chart := Perm4 × Pair

def piv (p : Chart) : Pair := (p.1 0,p.1 1)

def sees (A : Mat) (p : Chart) : Prop :=
  minors A (piv p) p.2 ≠ 0 ∨
  ((∀ s t, minors A s t = 0) ∧ (A (p.1 0) p.2.1 = 0 → A = 0))

lemma chart_exists (A : Mat) : ∃ p, sees A p := by
  by_cases h : ∀ s t, minors A s t = 0
  · by_cases hA : A = 0
    · exact ⟨(1,0,0),Or.inr ⟨h,fun _ => hA⟩⟩
    obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! he
      exact hA (Matrix.ext he)
    obtain ⟨k,hk⟩ := exists_ne i
    obtain ⟨σ,hσ,_⟩ := ordered_pivot (Ne.symm hk)
    refine ⟨(σ,j,j),Or.inr ⟨h,?_⟩⟩
    change A (σ 0) j = 0 → _
    rw [hσ]
    exact fun hx => False.elim (hij hx)
  · push Not at h
    obtain ⟨s,t,hm⟩ := h
    have hs : s.1 ≠ s.2 := by
      intro hh
      simp [minors,hh] at hm
    obtain ⟨σ,h₀,h₁⟩ := ordered_pivot hs
    exact ⟨(σ,t),Or.inl (by simpa [piv,h₀,h₁] using hm)⟩

def chartCode (p : Chart) (A : Mat) : Normal × Normal × Normal :=
  (A (p.1 0),A (p.1 1),
    ![A (p.1 2) p.2.1,A (p.1 2) p.2.2,A (p.1 3) p.2.1,A (p.1 3) p.2.2])

lemma chart_mem (p : Chart) (h : rowHeight A r) :
    chartCode p A ∈ cube 4 r ×ˢ cube 4 r ×ˢ cube 4 r := by
  refine mem_product.mpr ⟨mem_cube.mpr (fun i => abs_le.mp (h _ _)),
    mem_product.mpr ⟨mem_cube.mpr (fun i => abs_le.mp (h _ _)),mem_cube.mpr ?_⟩⟩
  intro i
  fin_cases i <;> simp [chartCode] <;> exact abs_le.mp (h _ _)

lemma chart_injective {p : Chart} (hA : Low A) (hB : Low B)
    (ha : sees A p) (hb : sees B p) (heq : chartCode p A = chartCode p B) : A = B := by
  have h₀ : A (p.1 0) = B (p.1 0) := congrArg Prod.fst heq
  have h₁ : A (p.1 1) = B (p.1 1) := congrArg (fun z => z.2.1) heq
  have hc : ∀ i, A i p.2.1 = B i p.2.1 ∧ A i p.2.2 = B i p.2.2 := by
    intro i
    obtain ⟨u,rfl⟩ := p.1.surjective i
    have h₂ := congrArg (fun z => z.2.2) heq
    fin_cases u
    · exact ⟨congrFun h₀ _,congrFun h₀ _⟩
    · exact ⟨congrFun h₁ _,congrFun h₁ _⟩
    · exact ⟨congrFun h₂ 0,congrFun h₂ 1⟩
    · exact ⟨congrFun h₂ 2,congrFun h₂ 3⟩
  have hm (s : Pair) : minors A s p.2 = minors B s p.2 := by
    simp only [minors,of_apply,(hc s.1).1,(hc s.1).2,(hc s.2).1,(hc s.2).2]
  rcases ha with ha | ⟨ha,ha₀⟩
  · ext i j
    apply mul_left_cancel₀ ha
    rw [expand_low hA (piv p) p.2 i j,hm (piv p),expand_low hB]
    simp only [hm,piv,h₀,h₁]
  obtain ⟨hb,hb₀⟩ := hb.resolve_left (not_not.mpr ((hm _).symm.trans (ha _ _)))
  by_cases h : A (p.1 0) p.2.1 = 0
  · exact (ha₀ h).trans (hb₀ ((congrFun h₀ _).symm.trans h)).symm
  ext i j
  apply mul_left_cancel₀ h
  have he := sub_eq_zero.mp (show A (p.1 0) p.2.1 * A i j -
    A i p.2.1 * A (p.1 0) j = 0 from ha (p.1 0,i) (p.2.1,j))
  rw [he,(hc i).1,h₀]
  exact (sub_eq_zero.mp (show B (p.1 0) p.2.1 * B i j -
    B i p.2.1 * B (p.1 0) j = 0 from hb (p.1 0,i) (p.2.1,j))).symm

theorem low_count (hr : 1 ≤ r) (S : Finset Mat)
    (hS : ∀ A ∈ S, rowHeight A r ∧ Low A) : S.card ≤ (384*3^12)*r^13 := by
  calc
    _ ≤ (2*r+1)^12 * (univ : Finset Chart).card := by
      apply witness_count S univ sees _
      · intro A _
        obtain ⟨p,hp⟩ := chart_exists A
        exact ⟨p,mem_univ _,hp⟩
      intro p _ T hT
      calc
        _ ≤ (cube 4 r ×ˢ cube 4 r ×ˢ cube 4 r).card := by
          apply card_le_card_of_injOn (chartCode p)
          · intro A hA
            exact chart_mem p (hS A (hT A hA).1).1
          · intro A hA B hB heq
            obtain ⟨hA,ha⟩ := hT A hA
            obtain ⟨hB,hb⟩ := hT B hB
            exact chart_injective (hS A hA).2 (hS B hB).2 ha hb heq
        _ = _ := by rw [card_product,card_product,card_cube];ring
    _ ≤ (3*r)^12 * 384 := by
      have h : (univ : Finset Chart).card = 384 := by
        simp [Chart,Perm4,Pair,Fintype.card_perm,Nat.factorial]
      rw [h]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (384*3^12)*r^12 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide))

end TwoMarked.Incidence.Decomposable

#print axioms TwoMarked.Incidence.Decomposable.low_count
