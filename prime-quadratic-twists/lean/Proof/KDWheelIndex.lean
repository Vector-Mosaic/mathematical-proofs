import Mathlib

/-!
# The projective multiplicative group of a quadratic finite field

Modulo base-field scalars the multiplicative group is cyclic of order q+1.
A numbering is determined by one choice of generator.
-/
noncomputable section
namespace PrimeTwists.Descent.Wheel

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [Algebra (ZMod q) K]

/-- A discrete logarithm modulo the base field. -/
structure Index (q : ℕ) [Fact q.Prime] (K : Type*) [Field K] [Algebra (ZMod q) K] where
  val : Kˣ → ZMod (q+1)
  surj : Function.Surjective val
  mul : ∀ u v, val (u * v) = val u + val v
  eq_iff : ∀ u v, val u = val v ↔ ∃ r : ZMod q, r • (u : K) = (v : K)

theorem nonempty_index [Finite K] (hK : Nat.card K = q * q) : Nonempty (Index q K) := by
  let f : (ZMod q)ˣ →* Kˣ := Units.map (algebraMap (ZMod q) K).toMonoidHom
  have hf : Function.Injective f := Units.map_injective (algebraMap (ZMod q) K).injective
  let H := f.range
  have hH : Nat.card H = q - 1 :=
    ((Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm).trans (by
      rw [Nat.card_units, Nat.card_zmod])
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have hc : Nat.card (Kˣ ⧸ H) = q + 1 := by
    have h := H.card_mul_index
    rw [hH, Subgroup.index_eq_card, Nat.card_units, hK] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q-1 by omega)
    rw [h, Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one]
    omega
  let e : (Kˣ ⧸ H) ≃* Multiplicative (ZMod (q+1)) :=
    mulEquivOfCyclicCardEq (hc.trans (Nat.card_zmod _).symm)
  let log : Kˣ →* Multiplicative (ZMod (q+1)) := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have hker (x : Kˣ) : log x = 1 ↔ x ∈ H := by
    change e (x : Kˣ ⧸ H) = 1 ↔ _
    rw [← map_one e, e.injective.eq_iff, QuotientGroup.eq_one_iff]
  refine ⟨⟨fun x => (log x).toAdd, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨x,hx⟩ := (e.surjective.comp (QuotientGroup.mk'_surjective H)) (Multiplicative.ofAdd i)
    exact ⟨x, congrArg Multiplicative.toAdd hx⟩
  · intro x y
    exact congrArg Multiplicative.toAdd (map_mul log x y)
  · intro u v
    change log u = log v ↔ _
    rw [eq_comm, ← div_eq_one, ← map_div, hker]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨↑a, ?_⟩
      rw [Algebra.smul_def]
      exact congrArg (fun x : Kˣ => (x : K)) (show f a * u = v by rw [ha, div_mul_cancel])
    · rintro ⟨a,ha⟩
      have hne : a ≠ 0 := by
        rintro rfl
        exact v.ne_zero (by simpa using ha.symm)
      have ha' : f (Units.mk0 a hne) * u = v := by
        apply Units.ext
        rw [Algebra.smul_def] at ha
        exact ha
      exact ⟨Units.mk0 a hne, by rw [← ha', mul_div_cancel_right]⟩

#print axioms nonempty_index
end PrimeTwists.Descent.Wheel
