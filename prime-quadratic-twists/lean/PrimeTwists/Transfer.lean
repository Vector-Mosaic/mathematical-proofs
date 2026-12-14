module

public import PrimeTwists.Spectrum

@[expose] public section

/-!
# From a single detection to a whole Frobenius class

This is the prime transfer of Section 6. The first theorem constructs an
open normal subgroup and a conjugacy class in its finite quotient. It does
not assume a density theorem. The second applies an explicit Chebotarev
hypothesis to that class.
-/

namespace PrimeTwists

variable {R G H ι B : Type*} [CommRing R] [Group G] [CommGroup H] [TopologicalSpace G]
variable [TopologicalSpace R]
variable [AddCommGroup B] [Module R B] [TopologicalSpace B] [ContinuousAdd B]
variable [ContinuousSMul R B] [Fintype ι] {D : Prescription G H}

private theorem continuous_weight (L : (ι → R) →ₗ[R] B) : Continuous L := by
  classical
  have hp (x : ι → R) : L x = ∑ i, x i • L (Pi.single i 1) := by
    have h : x = ∑ i, x i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    exact (congrArg L h).trans (by simp only [map_sum, map_smul])
  have hL : (⇑L) = (fun x : ι → R => ∑ i, x i • L (Pi.single i 1)) := funext hp
  rw [hL]
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

variable [ContinuousAdd R]

/-- The coarsest analytic input needed from the representations is continuity
of their entries. No bound on the denominators in the weight is used. -/
theorem Spectrum.continuous_trace_eval (E : Spectrum R ι D)
    (hρ : ∀ i a b, Continuous (fun g => E.ρ i g a b))
    (L : (ι → R) →ₗ[R] B) : Continuous (fun g => L (E.traces g)) := by
  refine (continuous_weight L).comp (continuous_pi ?_)
  intro i
  simp only [Spectrum.traces, Matrix.trace_fin_two]
  exact (hρ i 0 0).add (hρ i 1 1)

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- The right side describes the preimage of the conjugacy class of g in G/N.
It fixes a whole class rather than selecting a new quotient for each prime. -/
def FrobeniusClass (D : Prescription G H) (N : Subgroup G) (g : G) (p : ℕ) : Prop :=
  Nat.Coprime p D.M ∧ ∃ h : G, (h * g * h⁻¹)⁻¹ * D.frob p ∈ N

/-- For a fixed coefficient restriction F n = F[An], the stated expansion
refers to the theta product. The original m can be a composite index.
Only numbers prime to the modulus and of the prescribed signature are tested. -/
theorem transfer_class (E : Spectrum R ι D) (hρ : ∀ i a b, Continuous (fun g => E.ρ i g a b))
    (J : Filtration R B) (hclosed : ∀ k, IsClosed (J.level k : Set B))
    (F : ℕ → B) (L : (ι → R) →ₗ[R] B)
    (hint : ∀ n, D.allowed n → F n ∈ J.level 0)
    (hexp : ∀ n, D.allowed n → thetaMix D.M F n = L (E.a n))
    (t : ℕ) (hw : ∃ n, D.allowed n ∧ F n ∉ J.level t) :
    ∃ k, k + 1 ≤ t ∧ (∀ n, D.allowed n → F n ∈ J.level k) ∧
      ∃ (N : Subgroup G), N.Normal ∧ IsOpen (N : Set G) ∧ N.FiniteIndex ∧
        ∃ g : G, ∀ p, Nat.Prime p → FrobeniusClass D N g p →
          D.allowed p ∧ F p ∉ J.level (k + 1) := by
  obtain ⟨k, hkt, hall, n, hn, hout⟩ := J.first_gap D.allowed F t hint hw
  have hiff := fun m (hm : D.allowed m) =>
    J.theta_iff D.allowed F D.M k (Nat.zero_lt_of_lt D.big) D.pos D.residue hall hm
  have hnon : L (E.a n) ∉ J.level (k+1) := by
    rw [← hexp n hn, hiff n hn]
    exact hout
  obtain ⟨g, hg, ht⟩ := E.trace_witness L (J.level (k+1)) hn hnon
  let U : Set G := {x | D.χ x = D.s ∧ L (E.traces x) ∉ J.level (k+1)}
  have ho : IsOpen U := (D.open_fibres D.s).inter
    ((hclosed (k+1)).isOpen_compl.preimage (E.continuous_trace_eval hρ L))
  have hc : ∀ x y, x ∈ U → y*x*y⁻¹ ∈ U := by
    rintro x y ⟨hx, hnot⟩
    refine ⟨?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_comm (D.χ y), mul_inv_cancel_right, hx]
    · rwa [E.class_function]
  obtain ⟨N, hnorm, hopen, hf, hclass⟩ := class_inside U ho hc g ⟨hg, ht⟩
  refine ⟨k, hkt, hall, N, hnorm, hopen, hf, g, ?_⟩
  rintro p hp ⟨hcop, hmember⟩
  obtain ⟨hs, htr⟩ := hclass (D.frob p) hmember
  have hap : D.allowed p := ⟨hcop, (D.good p hp hcop).symm.trans hs⟩
  refine ⟨hap, ?_⟩
  rw [← hiff p hap, hexp p hap, E.prime p hp hcop]
  exact htr

/-- A witnessed threshold propagates to a positive lower proportion of primes.
For every prime in the class, membership at the threshold would imply
membership at the earlier separating level and hence a contradiction. -/
theorem transfer_primes (E : Spectrum R ι D) (hρ : ∀ i a b, Continuous (fun g => E.ρ i g a b))
    (J : Filtration R B) (hclosed : ∀ k, IsClosed (J.level k : Set B))
    (F : ℕ → B) (L : (ι → R) →ₗ[R] B)
    (hint : ∀ n, D.allowed n → F n ∈ J.level 0)
    (hexp : ∀ n, D.allowed n → thetaMix D.M F n = L (E.a n))
    (t : ℕ) (hw : ∃ n, D.allowed n ∧ F n ∉ J.level t)
    (hcheb : D.Chebotarev) :
    PrimeProportion (fun p => D.allowed p ∧ F p ∉ J.level t) := by
  obtain ⟨k, hkt, _, N, hn, ho, hf, g, hp⟩ :=
    transfer_class E hρ J hclosed F L hint hexp t hw
  apply (hcheb N hn ho hf g).mono
  intro p hprime h
  have hgap := hp p hprime h
  exact ⟨hgap.1, fun he => hgap.2 (J.anti hkt he)⟩

#print axioms Spectrum.continuous_trace_eval
#print axioms transfer_class
#print axioms transfer_primes

end PrimeTwists
