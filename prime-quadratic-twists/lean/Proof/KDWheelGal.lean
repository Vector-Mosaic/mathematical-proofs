import KDWheelSubgroup

/-!
# A locally constant character from the quadratic action on lines

The displacement of the line numbered zero determines the character.
Conjugation preserves displacement for an intertwiner commuting with θ
and negates it for one interchanging the two roots.
-/
noncomputable section
namespace PrimeTwists.Descent
open Module

variable {G : Type*} [Group G] {q : ℕ} [Fact q.Prime]
  {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

namespace Wheel

/-- Conjugation on a normal subgroup in the direction used in transfer. -/
def conjBy (H : Subgroup G) [H.Normal] (g : G) (h : H) : H :=
  ⟨g⁻¹ * (h : G) * g, (inferInstance : H.Normal).conj_mem' _ h.property _⟩

@[simp] theorem coe_conjBy (H : Subgroup G) [H.Normal] (g : G) (h : H) :
    (conjBy H g h : G) = g⁻¹ * (h : G) * g := rfl

def move (e : V ≃ₗ[ZMod q] V) (S : KDSubgroup q V) : KDSubgroup q V :=
  ⟨S.val.map e.toLinearMap.toAddMonoidHom,
    (AddSubgroup.card_map_of_injective e.injective).trans S.property⟩

theorem move_one (S : KDSubgroup q V) : move 1 S = S :=
  Subtype.ext S.val.map_id

theorem move_mul (e f : V ≃ₗ[ZMod q] V) (S : KDSubgroup q V) :
    move (e*f) S = move e (move f S) :=
  Subtype.ext (AddSubgroup.map_map S.val e.toLinearMap.toAddMonoidHom
    f.toLinearMap.toAddMonoidHom).symm

end Wheel
open Wheel

variable [TopologicalSpace G]

/-- Number all the lines simultaneously for the representation on H.
The resulting character is locally constant even if the intertwiners
were chosen independently for every ambient group element. -/
theorem exists_galois_wheel (θ : V →ₗ[ZMod q] V) (c : ZMod q)
    (hd : finrank (ZMod q) V = 2) (hn : ¬ IsSquare (1 - 4*c))
    (hθ : ∀ v, θ (θ v) = θ v - c • v)
    (H : Subgroup G) [H.Normal] (χ : G →* ℤˣ) (ρ : H →* (V ≃ₗ[ZMod q] V))
    (hl : IsLocallyConstant ρ)
    (hcomm : ∀ h v, ρ h (θ v) = θ (ρ h v))
    (hconj : ∀ g : G, ∃ e : V ≃ₗ[ZMod q] V,
      (∀ h v, e (ρ (conjBy H g h) v) = ρ h (e v)) ∧
      (χ g = 1 → ∀ v, e (θ v) = θ (e v)) ∧
      (χ g = -1 → ∀ v, e (θ v) = e v - θ (e v))) :
    ∃ (w : ZMod (q+1) ≃ KDSubgroup q V) (σ : H →* Multiplicative (ZMod (q+1))),
      IsLocallyConstant σ ∧
      (∀ h i, (w i).val.map (ρ h).toLinearMap.toAddMonoidHom =
        (w ((σ h).toAdd + i)).val) ∧
      (∀ h, ρ h = 1 → σ h = 1) ∧
      (∀ h, ¬ IsSquare (LinearMap.det (ρ h).toLinearMap) → Odd (σ h).toAdd.val) ∧
      (∀ g h, (σ (conjBy H g h)).toAdd = (χ g : ℤ) • (σ h).toAdd) := by
  obtain ⟨w,htr,href⟩ := exists_subgroup_wheel θ c hd hn hθ
  let d := fun e : V ≃ₗ[ZMod q] V => w.symm (move e (w 0))
  have hd₀ : d 1 = 0 := by simp only [d, move_one, Equiv.symm_apply_apply]
  have hdρ (h : H) :
      (∀ i, move (ρ h) (w i) = w (d (ρ h) + i)) ∧
      (¬ IsSquare (LinearMap.det (ρ h).toLinearMap) → Odd (d (ρ h)).val) := by
    obtain ⟨a,ha,ho⟩ := htr (ρ h) (hcomm h)
    have hm (i) : move (ρ h) (w i) = w (i + a) := Subtype.ext (ha i)
    have he : d (ρ h) = a := by simp only [d, hm, zero_add, Equiv.symm_apply_apply]
    rw [he]
    exact ⟨fun i => (hm i).trans (congrArg w (add_comm i a)),
      fun hdet => odd_val_of_not_even (ho hdet)⟩
  have hd_mul (h k : H) : d (ρ (h*k)) = d (ρ h) + d (ρ k) := by
    apply w.injective
    calc
      _ = move (ρ (h*k)) (w 0) := w.apply_symm_apply _
      _ = _ := by rw [map_mul, move_mul, (hdρ k).1, add_zero, (hdρ h).1]
  let σ : H →* Multiplicative (ZMod (q+1)) :=
    { toFun := fun h => Multiplicative.ofAdd (d (ρ h))
      map_one' := congrArg Multiplicative.ofAdd ((congrArg d (map_one ρ)).trans hd₀)
      map_mul' := fun h k => congrArg Multiplicative.ofAdd (hd_mul h k) }
  refine ⟨w, σ, hl.comp (fun e => Multiplicative.ofAdd (d e)),
    fun h i => congrArg Subtype.val ((hdρ h).1 i), ?_, fun h => (hdρ h).2, ?_⟩
  · intro h hρ
    exact congrArg Multiplicative.ofAdd ((congrArg d hρ).trans hd₀)
  intro g h
  obtain ⟨e,he,hp,hn⟩ := hconj g
  have heq : e * ρ (conjBy H g h) = ρ h * e := by
    ext v
    exact he h v
  have hx := congrArg (fun f => move f (w 0)) heq
  change move (e * ρ (conjBy H g h)) (w 0) = move (ρ h * e) (w 0) at hx
  rw [move_mul, move_mul, (hdρ _).1, add_zero] at hx
  change d (ρ (conjBy H g h)) = (χ g : ℤ) • d (ρ h)
  rcases Int.units_eq_one_or (χ g) with hs | hs
  · obtain ⟨a,ha,_⟩ := htr e (hp hs)
    have hm (i) : move e (w i) = w (i+a) := Subtype.ext (ha i)
    rw [hm, hm, zero_add, (hdρ h).1] at hx
    rw [hs, Units.val_one, one_smul]
    exact add_right_cancel (w.injective hx)
  · obtain ⟨a,ha⟩ := href e (hn hs)
    have hm (i) : move e (w i) = w (a-i) := Subtype.ext (ha i)
    rw [hm, hm, sub_zero, (hdρ h).1] at hx
    rw [hs, Units.val_neg, Units.val_one, neg_smul, one_smul]
    have he' := w.injective hx
    rw [sub_eq_add_neg, add_comm a] at he'
    exact neg_eq_iff_eq_neg.mp (add_right_cancel he')

#print axioms exists_galois_wheel
end PrimeTwists.Descent
