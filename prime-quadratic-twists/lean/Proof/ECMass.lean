import ECMassLower
import ECMassUpper
import ECMassHasse
import ECSSAction

/-!
# Supersingular isogeny connectivity by counting homomorphisms

For radius n divisible by p, each supersingular source supplies at least
6(p−1)n⁴/p isogenies of degree prime to p and at most n² to the labelled
targets. Two sources with no common target would contribute at most
11(p−1)n⁴/p together for all sufficiently large n. Composing with a dual
then gives an isogeny of degree prime to p.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {p : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
open Filter

omit [W.IsElliptic] [V.IsElliptic] in
private theorem eligible_upper {n : ℕ}
    (h : Finite (degreeBall W V n) ∧ p * Nat.card (degreeBall W V n) ≤ 22*n^4) :
    Finite (Eligible W V p n) ∧ p * Nat.card (Eligible W V p n) ≤ 22*n^4 := by
  have := h.1
  let e : Eligible W V p n ↪ degreeBall W V n := intoBall
  exact ⟨Finite.of_injective e e.injective,
    (Nat.mul_le_mul_left p (Nat.card_le_card_of_injective _ e.injective)).trans h.2⟩

private theorem compose [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    {U : WeierstrassCurve K} [U.IsElliptic] {n : ℕ}
    (f : Eligible W U p n) (g : Eligible V U p n) :
    ∃ φ : Isogeny W.toAffine V.toAffine, Sep φ := by
  refine ⟨g.val.dual.comp f.val, sep_degree (p := p) _ ?_⟩
  rw [degree_comp, degree_dual]
  exact g.property.2.mul_right f.property.2

theorem connected (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp : 3 < p) : ConnectedSS K p := by
  intro W V _ _ hw hv
  obtain ⟨hi,ht⟩ := target_bound K p hp
  let := Fintype.ofFinite (Targets K p)
  have hb (A : WeierstrassCurve K) [A.IsElliptic] :
      ∀ᶠ n : ℕ in atTop, ∀ t : Targets K p, Finite (Eligible A (Leg t.val) p n) ∧
        p * Nat.card (Eligible A (Leg t.val) p n) ≤ 22*n^4 := by
    exact eventually_all.mpr fun t => (upper hp A (Leg t.val)).mono fun _ h => eligible_upper h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hb W).and (hb V))
  let n := p * (N+1)
  have hpos : 0 < n := Nat.mul_pos (by omega) (by omega)
  have he : p * (p * (N+1)^2) = n^2 := by unfold n; ring
  obtain ⟨hW,hV⟩ := hN n ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have : ∀ t : Targets K p, Finite (Eligible W (Leg t.val) p n) := fun t => (hW t).1
  have : ∀ t : Targets K p, Finite (Eligible V (Leg t.val) p n) := fun t => (hV t).1
  by_contra h
  have hsum (t : Targets K p) :
      p * Nat.card (Eligible W (Leg t.val) p n) +
      p * Nat.card (Eligible V (Leg t.val) p n) ≤ 22*n^4 := by
    cases isEmpty_or_nonempty (Eligible W (Leg t.val) p n) with
    | inl hz => simpa using (hV t).2
    | inr ho =>
      have : IsEmpty (Eligible V (Leg t.val) p n) := ⟨fun g => h (compose ho.some g)⟩
      simpa using (hW t).2
  have hl := Nat.add_le_add (lower hp hw he) (lower hp hv he)
  have hu : p * Nat.card (Pool W p n) + p * Nat.card (Pool V p n) ≤ 11*(p-1)*n^4 := by
    simp only [Pool, Nat.card_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _t : Targets K p, 22*n^4 := Finset.sum_le_sum fun t _ => hsum t
      _ = 11 * (2 * Nat.card (Targets K p)) * n^4 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
  have hle := hl.trans hu
  have hz : 0 < (p-1)*n^4 := Nat.mul_pos (by omega) (pow_pos hpos _)
  rw [mul_assoc, mul_assoc] at hle
  omega

#print axioms connected
end PrimeTwists.Elliptic.Mass
