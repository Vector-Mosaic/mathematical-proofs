import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite estimate for nested dual lattices

Let D₀ ⊂ D ⊂ ℝᵈ have index p.  In the application D = Λᵛ, D₀ = Aᵛ.
Take k ≥ 1 with k ≤ p and 2k/U ≤ 1/r.  Write N(D,x) for the number
of points in the closed sup-norm box of radius x, including zero.

The main estimate is k N(D,1/U) ≤ p (1 + N(D₀,1/r)).  One argument
covers all successive minima.  Map the *whole* k-fold sumset to D/D₀
and translate each nonempty fibre by one of its members.

The proofs are dimension-independent.  The arithmetic identification of
the two lattices, the incidence counts and the Poisson estimates are
separate mathematical inputs.  No choice of lattice basis is needed.
-/

namespace TwoMarked.Dual

open Finset
open scoped Pointwise Classical

variable {d : ℕ} {D : AddSubgroup (Fin d → ℝ)}

/-- Order the ambient coordinates lexicographically.  The two translates
`(A ∖ {max A}) + min B` and `max A + B` are disjoint. -/
theorem sumset_lower (A B : Finset D) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let f : D → Lex (Fin d → ℝ) := fun x => toLex x.val
  have finj : Function.Injective f := fun x y h => Subtype.ext (toLex.injective h)
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image f hA
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image f hB
  have hd : Disjoint (A.erase a + {b}) ({a} + B) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨u,hu,v,hv,hev⟩ := mem_add.mp hz'
    simp only [mem_singleton] at hy hu
    subst y
    subst u
    obtain ⟨hne,hxA⟩ := mem_erase.mp hx
    have hxlt := lt_of_le_of_ne (hmax x hxA) (fun he => hne (finj he))
    have hlt : f x + f b < f a + f v := add_lt_add_of_lt_of_le hxlt (hmin v hv)
    have heq : f a + f v = f x + f b := congrArg f hev
    exact (ne_of_lt hlt) heq.symm
  have hin : (A.erase a + {b}) ∪ ({a} + B) ⊆ A + B :=
    union_subset (add_subset_add (erase_subset _ _) (singleton_subset_iff.mpr hb))
      (add_subset_add (singleton_subset_iff.mpr ha) (Subset.refl B))
  have hc := card_le_card hin
  rw [card_union_of_disjoint hd, card_add_singleton, card_singleton_add,
    card_erase_of_mem ha] at hc
  omega

/-- The k-fold sumset of a nonempty finite set has at least
`1 + k (|B| − 1)` elements.  This version avoids natural subtraction. -/
theorem iterated_lower (B : Finset D) (hB : B.Nonempty) (k : ℕ) :
    k * B.card + 1 ≤ (k • B).card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨x,hx⟩ := hB
    have h := sumset_lower (k • B) B ⟨k • x, nsmul_mem_nsmul hx⟩ ⟨x,hx⟩
    rw [succ_nsmul, Nat.succ_mul]
    omega

/-- The ambient Pi norm is the sup norm, including in dimension sixteen. -/
theorem iterated_radius {B : Finset D} {ρ : ℝ}
    (hb : ∀ x ∈ B, ‖x‖ ≤ ρ) (k : ℕ) :
    ∀ x ∈ k • B, ‖x‖ ≤ k * ρ := by
  induction k with
  | zero =>
    intro x hx
    simp only [zero_smul, mem_zero] at hx
    simp [hx]
  | succ k ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le y z).trans (add_le_add (ih y hy) (hb z hz))

/-- Count the fibres of the quotient map on any bounded finite subset X.
The finite set C must contain the entire indicated D₀-box. -/
theorem quotient_fibres (D₀ : AddSubgroup D) [D₀.FiniteIndex]
    (X C : Finset D) {τ σ : ℝ}
    (hX : ∀ x ∈ X, ‖x‖ ≤ τ)
    (hC : ∀ x ∈ D₀, ‖x‖ ≤ σ → x ∈ C)
    (hr : 2 * τ ≤ σ) :
    X.card ≤ D₀.index * C.card := by
  let _ := Fintype.ofFinite (D ⧸ D₀)
  let f : D → D ⧸ D₀ := fun x => x
  have hf : ∀ b ∈ (univ : Finset (D ⧸ D₀)), (X.filter fun x => f x = b).card ≤ C.card := by
    intro b _
    by_cases hn : (X.filter fun x => f x = b).Nonempty
    · obtain ⟨y,hy⟩ := hn
      obtain ⟨hyX,hfy⟩ := mem_filter.mp hy
      apply card_le_card_of_injOn (fun x => x - y)
      · intro x hx
        obtain ⟨hxX,hfx⟩ := mem_filter.mp hx
        apply hC
        · exact QuotientAddGroup.eq_iff_sub_mem.mp (hfx.trans hfy.symm)
        · exact (norm_sub_le x y).trans ((add_le_add (hX x hxX) (hX y hyX)).trans
            (by rwa [← two_mul]))
      · exact fun _ _ _ _ he => sub_left_inj.mp he
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _
  have he := card_le_mul_card_image_of_maps_to (fun x _ => mem_univ (f x)) C.card hf
  rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, mul_comm]
  rwa [card_univ] at he

/-- All the points in the indicated closed box.  Discreteness suffices
for finiteness because a discrete subgroup is closed and the ambient
space is finite dimensional. -/
noncomputable def box (D : AddSubgroup (Fin d → ℝ)) [DiscreteTopology D]
    (ρ : ℝ) : Finset D :=
  ((AddSubgroup.isClosed_of_discreteTopology (U := D)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall 0 ρ)).finite_of_discrete.toFinset

@[simp]
theorem mem_box [DiscreteTopology D] (x : D) (ρ : ℝ) : x ∈ box D ρ ↔ ‖x‖ ≤ ρ := by
  simp [box, Metric.mem_closedBall, dist_zero_right]

/-- An exact bound retaining the additive constant.  The set on the right
is the full sublattice box, even if the smaller box has just one point. -/
theorem dual_box_exact [DiscreteTopology D] (D₀ : AddSubgroup D) [D₀.FiniteIndex]
    (k : ℕ) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hscale : 2 * k * ρ ≤ σ) :
    k * (box D ρ).card + 1 ≤
      D₀.index * ((box D σ).filter (· ∈ D₀)).card + k := by
  have hz : (box D ρ).Nonempty := ⟨0, by simpa using hρ⟩
  have hN := iterated_lower (box D ρ) hz k
  refine hN.trans (Nat.add_le_add_right ?_ k)
  apply quotient_fibres D₀ _ _ (τ := k * ρ) (σ := σ)
  · exact iterated_radius (fun x hx => (mem_box x _).mp hx) k
  · exact fun x hx h => mem_filter.mpr ⟨(mem_box x σ).mpr h, hx⟩
  · rwa [← mul_assoc]

/-- Dual-box estimate for every discrete D in ℝᵈ and finite-index D₀ ≤ D.
Use ρ = 1/U, σ = 1/r and k = floor(T^η) in the sieve. -/
theorem dual_box [DiscreteTopology D] (D₀ : AddSubgroup D) [D₀.FiniteIndex]
    {k : ℕ} (hk : k ≤ D₀.index) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hscale : 2 * k * ρ ≤ σ) :
    k * (box D ρ).card ≤
      D₀.index * (1 + ((box D σ).filter (· ∈ D₀)).card) := by
  have h := dual_box_exact D₀ k hρ hscale
  rw [Nat.mul_add, Nat.mul_one]
  omega


/-- The pointwise transfer in the hypercube sieve.  Here p is the
index of D₀ in D.  The two inputs hΛ and hA are exactly the Gaussian
Poisson estimates after clearing the appropriate determinant factors.
They are *hypotheses*.  The conclusion counts actual primal boxes. -/
theorem poisson_transfer
    {Λ A D : AddSubgroup (Fin 16 → ℝ)}
    [DiscreteTopology Λ] [DiscreteTopology A] [DiscreteTopology D]
    (D₀ : AddSubgroup D) [D₀.FiniteIndex]
    {p m : ℕ} (hp : 0 < p) (hi : D₀.index = p) (hm : m ≤ p)
    {U r C₁ C₂ : ℝ} (hU : 0 < U) (hscale : 2 * m * (1 / U) ≤ 1 / r)
    (hc : 0 ≤ C₁)
    (hΛ : (p : ℝ)^6 * ((box Λ U).card / U^16) ≤ C₁ * (box D (1/U)).card)
    (hA : (((box D (1/r)).filter (· ∈ D₀)).card : ℝ) ≤
      C₂ * (p : ℝ)^5 * ((box A r).card / r^16)) :
    m * ((box Λ U).card / U^16) ≤ C₁ * (1 / (p : ℝ)^5 + C₂ * ((box A r).card / r^16)) := by
  have aux := dual_box D₀ (show m ≤ D₀.index by rwa [hi]) (by positivity : 0 ≤ 1 / U) hscale
  rw [hi] at aux
  have hbox : (m : ℝ) * (box D (1/U)).card ≤
      p * (1 + (((box D (1/r)).filter (· ∈ D₀)).card : ℝ)) := by exact_mod_cast aux
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ (pow_pos hp' 6)
  calc
    _ = (m : ℝ) * (p^6 * ((box Λ U).card / U^16)) := by ring
    _ ≤ (m : ℝ) * (C₁ * (box D (1/U)).card) := mul_le_mul_of_nonneg_left hΛ (by positivity)
    _ = C₁ * ((m : ℝ) * (box D (1/U)).card) := by ring
    _ ≤ C₁ * (p * (1 + C₂ * (p : ℝ)^5 * ((box A r).card / r^16))) :=
      mul_le_mul_of_nonneg_left
        (hbox.trans (mul_le_mul_of_nonneg_left (add_le_add_right hA _) hp'.le)) hc
    _ = _ := by field_simp


/-- Summing the determinant term over a dyad of primes (or over any
positive integers with the indicated lower bound and cardinality).
Each flag lives in four copies of the projective line. -/
theorem flag_error {ι : Type*} (P : Finset ℕ) (X : ℕ → Finset ι)
    {T : ℝ} (hT : 0 < T) (hl : ∀ p ∈ P, T ≤ p)
    (hn : P.card ≤ 2 * T) (hf : ∀ p ∈ P, (X p).card ≤ (p + 1)^4) :
    (∑ p ∈ P, ∑ _x ∈ X p, 1 / (p : ℝ)^5) ≤ 32 := by
  have aux (p : ℕ) (h : p ∈ P) : (∑ _x ∈ X p, 1 / (p : ℝ)^5) ≤ 16 / T := by
    have hp : 0 < (p : ℝ) := hT.trans_le (hl p h)
    have hpn : 1 ≤ p := by exact_mod_cast hp
    have h1 : p + 1 ≤ 2 * p := by omega
    have hx : ((X p).card : ℝ) ≤ (2 * (p : ℝ))^4 := by
      exact_mod_cast (hf p h).trans (Nat.pow_le_pow_left h1 4)
    rw [sum_const, nsmul_eq_mul]
    calc
      _ ≤ (2 * (p : ℝ))^4 * (1 / (p : ℝ)^5) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = 16 / (p : ℝ) := by field_simp; ring
      _ ≤ 16 / T := div_le_div_of_nonneg_left (by norm_num) hT (hl p h)
  calc
    _ ≤ ∑ _p ∈ P, 16 / T := sum_le_sum aux
    _ = (P.card : ℝ) * (16 / T) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * T) * (16 / T) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 32 := by field_simp; ring

/-- The dyadic incidence-to-box transfer.  Specialize f to the normalized
Λ-count, g to the normalized A-count, and use poisson_transfer for hfg.
The incidence bound I is an independent geometric input. -/
theorem dyadic_transfer {ι : Type*} (P : Finset ℕ) (X : ℕ → Finset ι)
    {T : ℝ} (hT : 0 < T) (hl : ∀ p ∈ P, T ≤ p)
    (hn : P.card ≤ 2 * T) (hf : ∀ p ∈ P, (X p).card ≤ (p + 1)^4)
    {m C₁ C₂ I : ℝ} (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂)
    (f g : ℕ → ι → ℝ)
    (hfg : ∀ p ∈ P, ∀ x ∈ X p, m * f p x ≤ C₁ * (1 / (p : ℝ)^5 + C₂ * g p x))
    (hI : (∑ p ∈ P, ∑ x ∈ X p, g p x) ≤ I) :
    m * (∑ p ∈ P, ∑ x ∈ X p, f p x) ≤ C₁ * (32 + C₂ * I) := by
  calc
    _ = ∑ p ∈ P, ∑ x ∈ X p, m * f p x := by simp only [Finset.mul_sum]
    _ ≤ ∑ p ∈ P, ∑ x ∈ X p, C₁ * (1 / (p : ℝ)^5 + C₂ * g p x) :=
      sum_le_sum (fun p hp => sum_le_sum (hfg p hp))
    _ = C₁ * ((∑ p ∈ P, ∑ _x ∈ X p, 1 / (p : ℝ)^5) +
        C₂ * (∑ p ∈ P, ∑ x ∈ X p, g p x)) := by
      simp only [Finset.mul_sum, mul_add, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (flag_error P X hT hl hn hf) (mul_le_mul_of_nonneg_left hI hc₂)) hc₁

end TwoMarked.Dual

#print axioms TwoMarked.Dual.dual_box
#print axioms TwoMarked.Dual.poisson_transfer
#print axioms TwoMarked.Dual.dyadic_transfer
