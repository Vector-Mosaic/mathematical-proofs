import KDWheel

/-!
# Projective lines as additive subgroups of prime order

These equivalences also apply to a torsion module when its elements are
already regarded as points of order dividing q.
-/
noncomputable section
namespace PrimeTwists.Descent
open Module

variable {q : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

abbrev KDSubgroup (q : ℕ) (V : Type*) [AddCommGroup V] :=
  {S : AddSubgroup V // Nat.card S = q}

theorem line_card_iff (L : Submodule (ZMod q) V) :
    Nat.card L = q ↔ finrank (ZMod q) L = 1 := by
  constructor
  · intro h
    have : Finite L := Nat.finite_of_card_ne_zero
      (h.symm ▸ (Fact.out : q.Prime).ne_zero)
    have : Module.Finite (ZMod q) L := .of_finite
    apply (Nat.pow_right_inj (Fact.out : q.Prime).one_lt).mp
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod] at h
    rw [pow_one]
    exact h
  · intro h
    have : Module.Finite (ZMod q) L := finite_of_finrank_pos (by rw [h]; decide)
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod, h, pow_one]

/-- Forgetting the scalar action identifies lines with subgroups of order q. -/
def KDLine.subgroupEquiv (q : ℕ) [Fact q.Prime] (V : Type*) [AddCommGroup V]
    [Module (ZMod q) V] : KDLine q V ≃ KDSubgroup q V where
  toFun L := ⟨L.val.toAddSubgroup, (line_card_iff L.val).mpr L.property⟩
  invFun S := ⟨AddSubgroup.toZModSubmodule q S.val, (line_card_iff _).mp S.property⟩
  left_inv _ := Subtype.ext (Submodule.toAddSubgroup_injective
    (AddSubgroup.toZModSubmodule_toAddSubgroup _ _))
  right_inv _ := Subtype.ext (AddSubgroup.toZModSubmodule_toAddSubgroup _ _)

@[simp]
theorem KDLine.subgroupEquiv_val (L : KDLine q V) :
    (subgroupEquiv q V L).val = L.val.toAddSubgroup := rfl

@[simp]
theorem KDLine.subgroupEquiv_symm_val (S : KDSubgroup q V) :
    ((subgroupEquiv q V).symm S).val = AddSubgroup.toZModSubmodule q S.val := rfl

theorem KDLine.subgroupEquiv_map (L M : KDLine q V) (g : V →ₗ[ZMod q] V) :
    (subgroupEquiv q V L).val.map g.toAddMonoidHom = (subgroupEquiv q V M).val ↔
      L.val.map g = M.val := by
  rw [← Submodule.toAddSubgroup_inj (L.val.map g) M.val, Submodule.map_toAddSubgroup]
  rfl

theorem Wheel.odd_val_of_not_even {n : ℕ} [NeZero n] {d : ZMod n} (h : ¬ Even d) :
    Odd d.val := by
  apply Nat.not_even_iff_odd.mp
  intro hd
  exact h (by simpa using (hd.natCast : Even (d.val : ZMod n)))

theorem Wheel.odd_of_not_even {n : ℕ} [NeZero n] {d : ZMod n} (h : ¬ Even d) :
    Odd d := by
  simpa using ((odd_val_of_not_even h).natCast : Odd (d.val : ZMod n))

/-- The same numbering for the additive subgroups of order q. -/
theorem exists_subgroup_wheel (θ : V →ₗ[ZMod q] V) (c : ZMod q)
    (hd : finrank (ZMod q) V = 2) (hn : ¬ IsSquare (1 - 4*c))
    (hθ : ∀ v, θ (θ v) = θ v - c • v) :
    ∃ w : ZMod (q+1) ≃ KDSubgroup q V,
      (∀ g : V ≃ₗ[ZMod q] V, (∀ v, g (θ v) = θ (g v)) →
        ∃ d : ZMod (q+1), (∀ i, (w i).val.map g.toLinearMap.toAddMonoidHom = (w (i+d)).val) ∧
          (¬ IsSquare (LinearMap.det g.toLinearMap) → ¬ Even d)) ∧
      (∀ g : V ≃ₗ[ZMod q] V, (∀ v, g (θ v) = g v - θ (g v)) →
        ∃ b : ZMod (q+1), ∀ i, (w i).val.map g.toLinearMap.toAddMonoidHom = (w (b-i)).val) := by
  obtain ⟨w,h₁,h₂⟩ := exists_wheel θ c hd hn hθ
  refine ⟨w.trans (KDLine.subgroupEquiv q V), ?_, ?_⟩
  · intro g hg
    obtain ⟨d,hd₁,hd₂⟩ := h₁ g hg
    exact ⟨d, fun i => (KDLine.subgroupEquiv_map _ _ _).mpr (hd₁ i), hd₂⟩
  · intro g hg
    obtain ⟨b,hb⟩ := h₂ g hg
    exact ⟨b, fun i => (KDLine.subgroupEquiv_map _ _ _).mpr (hb i)⟩

#print axioms KDLine.subgroupEquiv
#print axioms Wheel.odd_of_not_even
#print axioms exists_subgroup_wheel
end PrimeTwists.Descent
