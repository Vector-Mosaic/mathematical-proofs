import OrbitOrient

/-! For each slot there is exactly one rational orbit with a branch
in that slot. There are at most four such orbits in the whole fibre,
even when the marked classes are dependent modulo doubling. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
open QuarticGap
local notation "rotate" => QuarticGap.orient

variable {K : Type} [Field K] {B D : Mat K} {a b r s : K}

omit [Field K] in
theorem swapPair_involutive : Function.Involutive (swapPair (K := K)) := by
  intro M
  ext i j
  fin_cases i <;> rfl

omit [Field K] in
theorem rotate_injective (i : Fin 4) : Function.Injective (fun X : Mat K => rotate X i) := by
  fin_cases i
  · exact Function.injective_id
  · exact swapPair_involutive.injective
  · exact Matrix.transpose_injective
  · exact swapPair_involutive.injective.comp Matrix.transpose_injective

omit [Field K] in
theorem reroute_surj (i : Fin 4) (f : Fin 4 → Small K) :
    ∃ g, reroute g i = f := by
  fin_cases i
  · exact ⟨f,rfl⟩
  · exact ⟨![f 1,f 0,f 2,f 3],by funext j; fin_cases j <;> rfl⟩
  · exact ⟨![f 2,f 3,f 0,f 1],by funext j; fin_cases j <;> rfl⟩
  · exact ⟨![f 2,f 3,f 1,f 0],by funext j; fin_cases j <;> rfl⟩

theorem rotate_recover {i : Fin 4} (h : ∃ g : G K, g • rotate B i = rotate D i) :
    ∃ g : G K, g • B = D := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,rfl⟩ := project_surjective g
  obtain ⟨m,hm⟩ := reroute_surj i f.val
  have hf : factor m = 1 := by rw [← reroute_factor m i,hm,f.property]
  refine ⟨project ⟨m,hf⟩,rotate_injective i ?_⟩
  change rotate (transform m B) i = rotate D i
  rw [orient_transform,hm]
  exact hg

variable [CharZero K]

theorem root_orbit (hl : label B = (a,b,r,s)) (hd : (weier a b r s).Δ ≠ 0)
    (hr : r+2*s ≠ 0) (i : Fin 4) :
    HasRoot B i ↔ ∃ g : G K, g • B0 a b r (lastMark i r s) = rotate B i := by
  exact (zero_iff_root (label_orient hl i) (by rw [weier_orient]; exact hd)
    (lastMark_regular hr i)).symm

theorem same_slot (hb : label B = (a,b,r,s)) (hc : label D = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0) {i : Fin 4}
    (h : HasRoot B i) (h' : HasRoot D i) :
    ∃ g : G K, g • B = D := by
  obtain ⟨g,hg⟩ := (root_orbit hb hd hr i).mp h
  obtain ⟨f,hf⟩ := (root_orbit hc hd hr i).mp h'
  apply rotate_recover (i := i)
  exact ⟨f*g⁻¹,by rw [mul_smul,← hg,inv_smul_smul,hf]⟩

theorem at_most_four {α : Type} {X : α → Mat K} (hd : (weier a b r s).Δ ≠ 0)
    (hr : r+2*s ≠ 0) (hl : ∀ u, label (X u) = (a,b,r,s))
    (he : ∀ u v, (∃ g : G K, g • X u = X v) → u = v)
    (h : ∀ u, ¬ Irreducible (X u)) :
    Finite α ∧ Nat.card α ≤ 4 := by
  have hu (u : α) : ∃ i, HasRoot (X u) i := by
    by_contra! hr'
    exact h u hr'
  choose slot hs using hu
  have hi : Function.Injective slot := by
    intro u v huv
    exact he u v (same_slot (hl u) (hl v) hd hr (hs u) (huv.symm ▸ hs v))
  exact ⟨Finite.of_injective slot hi, by simpa using Nat.card_le_card_of_injective slot hi⟩

end TwoMarked.Orbit
