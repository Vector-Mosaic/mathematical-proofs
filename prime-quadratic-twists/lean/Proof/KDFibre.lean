import PrimeTwists.Fibre
import KDInr

/-!
# Inertia at a good odd prime

We work at the place of the chosen Frobenius. Composing its lift with
inertia leaves its effect on reduction unchanged. The kernel of reduction
has no nonzero 2-power torsion, so each division point of an inertia-fixed
point is itself fixed.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve
open TateReduction

variable {E : ShortCurve} {q : ℕ} [Fact q.Prime]

/-- An element of inertia acts trivially after reduction at its own place. -/
theorem inert_red (s : Fibre E q) {g : GQ}
    (hg : ∀ x, s.v x ≤ 1 → s.v (g x - x) < 1) (P : Tate.Points E.model) :
    s.red (Tate.act E.model g P) = s.red P := by
  have hgf : ∀ x, s.v x ≤ 1 →
      s.v ((g * frob q) x - x ^ Fintype.card (ZMod q)) < 1 := by
    intro x hx
    have hf := s.congr_card x hx
    have he : s.v (frob q x) ≤ 1 := by
      have hpow : s.v (x ^ Fintype.card (ZMod q)) ≤ 1 := by
        rw [map_pow]
        exact pow_le_one' hx _
      have hh := s.v.map_add_le hf.le hpow
      rwa [sub_add_cancel] at hh
    change s.v (g (frob q x) - x ^ Fintype.card (ZMod q)) < 1
    have h' := s.v.map_add_lt (hg (frob q x) he) hf
    rwa [sub_add_sub_cancel] at h'
  let Q := (Tate.act E.model (frob q)).symm P
  have hQ : Tate.act E.model (frob q) Q = P := (Tate.act E.model (frob q)).apply_symm_apply _
  have e := (reduce_equivariant E.model s.v s.C s.eqn (g * frob q) hgf Q).symm.trans
    (reduce_equivariant E.model s.v s.C s.eqn (frob q) s.congr_card Q)
  rw [Tate.act_mul, hQ] at e
  exact e

/-- Triviality on reduction upgrades to equality on any 2-power division
fibre over a fixed point. -/
theorem fixed_of_inert_red (s : Fibre E q) {g : GQ}
    (h : ∀ P : Tate.Points E.model, s.red (Tate.act E.model g P) = s.red P)
    (j : ℕ) (T : Tate.Points E.model)
    (ht : Tate.act E.model g ((2 ^ j : ℕ) • T) = (2 ^ j : ℕ) • T) :
    Tate.act E.model g T = T := by
  apply sub_eq_zero.mp
  apply s.faithful _ j
  · rw [nsmul_sub, ← map_nsmul, ht, sub_self]
  · rw [map_sub, h, sub_self]

theorem inert_red_torsion (s : Fibre E q) {g : GQ}
    (h : ∀ P : Tate.Points E.model, s.red (Tate.act E.model g P) = s.red P)
    (j : ℕ) (T : Tate.Points E.model) (ht : (2 ^ j : ℕ) • T = 0) :
    Tate.act E.model g T = T :=
  fixed_of_inert_red s h j T (by rw [ht, map_zero])

theorem inert_red_division (s : Fibre E q) {g : GQ}
    (h : ∀ P : Tate.Points E.model, s.red (Tate.act E.model g P) = s.red P)
    (j : ℕ) (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (ht : (2 ^ j : ℕ) • T = Tate.rational E.model R) :
    Tate.act E.model g T = T :=
  fixed_of_inert_red s h j T (by rw [ht, Tate.act_rational])

/-- The given fibre sees inertia for the distinguished place of q. -/
abbrev FibreInertia (s : Fibre E q) : Prop :=
  ∀ g : GQ, Inr q g →
    ∀ P : Tate.Points E.model, s.red (Tate.act E.model g P) = s.red P

theorem fibre_inr_of_equiv (s : Fibre E q) (hs : s.v.IsEquiv (valuation q)) :
    FibreInertia s := by
  intro g hg
  exact inert_red s (g := g) (fun x hx =>
    hs.lt_one_iff_lt_one.mpr (hg x (hs.le_one_iff_le_one.mp hx)))

/-- Keep the identification of the valuation when choosing good reduction. -/
theorem canonical_fibre_away (E : ShortCurve) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → ∀ [Fact p.Prime],
      ∃ s : Fibre E p, s.v.IsEquiv (valuation p) := by
  obtain ⟨n, hn, hn'⟩ := Tate.good_reduction_away.{0} E.model
  refine ⟨n * 2, ?_⟩
  intro p hgt hp
  have hc : p.Coprime (n * 2) := hp.out.coprime_iff_not_dvd.mpr
    (fun hd => not_lt.mpr (Nat.le_of_dvd (by positivity) hd) hgt)
  obtain ⟨hc, h2⟩ := Nat.coprime_mul_iff_right.mp hc
  have ho : p ≠ 2 := fun h => hp.out.coprime_iff_not_dvd.mp h2 (h ▸ dvd_refl _)
  obtain ⟨hi, hg, C, he, heq⟩ := hn' p hc (valuation p) (valuation_prime p)
  let s : Fibre E p := {
    odd := ho, Γ := (place p).ValueGroup, v := valuation p
    above := valuation_prime p, congr := valuation_frob p
    integral := hi, good := hg, C := C, elliptic := he, eqn := heq }
  exact ⟨s, Valuation.isEquiv_of_val_le_one (fun _ => Iff.rfl)⟩

theorem fibre_inr_away (E : ShortCurve) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → ∀ [Fact p.Prime], ∃ s : Fibre E p, FibreInertia s := by
  obtain ⟨N, hN⟩ := canonical_fibre_away E
  refine ⟨N, ?_⟩
  intro p hp _
  obtain ⟨s, hs⟩ := hN p hp
  exact ⟨s, fibre_inr_of_equiv s hs⟩

/-- At all sufficiently large primes choose both good equations at the
same place. The twist isomorphism preserves the kernel of reduction. -/
theorem twist_fibres_inr_away (B : ShortCurve) (d : ℤ) (hd : (d : ℚ) ≠ 0)
    (χ : QuadraticAction d) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → ∀ [Fact p.Prime],
      ∃ s : Fibre B p, ∃ s' : Fibre (B.twist d hd) p, FibreInertia s' ∧
        ∀ X, s.red (Tate.twistEquiv B hd χ X) = 0 ↔ s'.red X = 0 := by
  obtain ⟨N, hN⟩ := canonical_fibre_away B
  obtain ⟨n, hn, hgood⟩ := Tate.good_reduction_away.{0} (B.twist d hd).model
  refine ⟨max N (n * d.natAbs), ?_⟩
  intro p hp hp'
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hp
  obtain ⟨s, hs⟩ := hN p h₁
  have hnz := mul_ne_zero hn (Int.natAbs_ne_zero.mpr χ.nonzero)
  have hc : p.Coprime (n * d.natAbs) := hp'.out.coprime_iff_not_dvd.mpr
    (fun h => not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) h) h₂)
  obtain ⟨hC, hu⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨hi, hg, C, he, heq⟩ := hgood p hC s.v s.above
  let s' : Fibre (B.twist d hd) p := {
    odd := s.odd, Γ := s.Γ, v := s.v
    above := s.above, congr := s.congr
    integral := hi, good := hg, C := C, elliptic := he, eqn := heq }
  refine ⟨s, s', fibre_inr_of_equiv s' hs, fun X => ?_⟩
  have h : addOrderOf (s.red (Tate.twistEquiv B hd χ X)) = addOrderOf (s'.red X) :=
    Tate.twist_reduce_order B hd χ s.v (Tate.int_unit_of_coprime s.v s.above hu)
      s.C s.eqn C heq X
  simpa only [addOrderOf_dvd_iff_nsmul_eq_zero, one_nsmul] using
    iff_of_eq (congrArg (fun n : ℕ => n ∣ 1) h)

#print axioms inert_red
#print axioms inert_red_torsion
#print axioms inert_red_division
#print axioms fibre_inr_away
#print axioms twist_fibres_inr_away

end PrimeTwists.Descent
