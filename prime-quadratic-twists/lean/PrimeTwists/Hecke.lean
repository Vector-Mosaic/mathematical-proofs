module

public import Mathlib

@[expose] public section

/-!
# Single traces of prescribed quadratic signature

Hecke eigenvalues at a positive integer are tuples indexed by the eigenforms.
The recurrence below handles repeated prime divisors directly. It expresses each
tuple of nontrivial signature as a linear combination of single traces over the
coefficient ring itself.
-/

namespace PrimeTwists

section

variable {R G H ι : Type*} [CommRing R] [Group G] [CommGroup H]

/-- The scalar term from an empty product is allowed only in the identity fibre. -/
private def heckeFiber (T : G → ι → R) (χ : G →* H) (s : H) : Submodule R (ι → R) :=
  Submodule.span R {x | x ∈ T '' {g | χ g = s} ∨ (s = 1 ∧ x = 1)}

private theorem trace_mem_heckeFiber (T : G → ι → R) (χ : G →* H) {g : G} {s : H}
    (hg : χ g = s) : T g ∈ heckeFiber T χ s :=
  Submodule.subset_span (Or.inl ⟨g, hg, rfl⟩)

/-- Multiplying by a trace shifts the signature. Both terms in the trace
identity have the same signature because taking inverses preserves it. -/
private theorem trace_mul_heckeFiber (T : G → ι → R) (δ : G → R)
    (trace_mul : ∀ g h, T g * T h = T (g * h) + δ h • T (g * h⁻¹))
    (χ : G →* H) (hχ : ∀ g, (χ g)⁻¹ = χ g)
    (g : G) {s : H} {x : ι → R} (hx : x ∈ heckeFiber T χ s) :
    T g * x ∈ heckeFiber T χ (χ g * s) := by
  unfold heckeFiber at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨h, hh, rfl⟩ | ⟨rfl, rfl⟩
    · change χ h = s at hh
      rw [trace_mul]
      refine Submodule.add_mem _ (trace_mem_heckeFiber _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · rw [map_mul, hh]
      · exact trace_mem_heckeFiber T χ (by rw [map_mul, map_inv, hχ, hh])
    · rw [mul_one, mul_one]
      exact trace_mem_heckeFiber T χ rfl
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

end

/-- At every allowed positive index of nontrivial signature, the Hecke tuple
belongs to the span over the base ring of traces of that same signature.
Only the common determinant and the two-dimensional trace identity enter. -/
theorem hecke_span {R G H ι : Type*} [CommRing R] [Group G] [CommGroup H]
    (T : G → ι → R) (δ : G → R)
    (trace_mul : ∀ g h, T g * T h = T (g * h) + δ h • T (g * h⁻¹))
    (χ : G →* H) (hχ : ∀ g, (χ g)⁻¹ = χ g)
    (ok : ℕ → Prop) (divclosed : ∀ n m, ok n → m ∣ n → ok m)
    (sig : ℕ → H) (hsig1 : sig 1 = 1) (frob : ℕ → G)
    (hsigmul : ∀ p n, Nat.Prime p → ok (p * n) → sig (p * n) = χ (frob p) * sig n)
    (a : ℕ → ι → R) (ha1 : a 1 = 1)
    (hrec : ∀ p n, Nat.Prime p → ok (p * n) →
      a (p * n) = T (frob p) * a n - (if p ∣ n then δ (frob p) • a (n / p) else 0))
    {n : ℕ} (hgood : ok n) (hpos : 0 < n) (hsig : sig n ≠ 1) :
    a n ∈ Submodule.span R (T '' {g | χ g = sig n}) := by
  -- Keep the scalar generator in intermediate fibres, since a divisor may
  -- have trivial signature even when the original index does not.
  have aux : ∀ k, ok k → 0 < k → a k ∈ heckeFiber T χ (sig k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hkpos
      by_cases h1 : k = 1
      · rw [h1, ha1, hsig1]
        exact Submodule.subset_span (Or.inr ⟨rfl, rfl⟩)
      obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hm : ok m := divclosed _ _ hk (dvd_mul_left m p)
      have hmpos : 0 < m := pos_of_mul_pos_right hkpos (Nat.zero_le p)
      have hmlt : m < p * m := lt_mul_of_one_lt_left hmpos hp.one_lt
      rw [hrec p m hp hk]
      refine Submodule.sub_mem _ ?_ ?_
      · rw [hsigmul p m hp hk]
        exact trace_mul_heckeFiber T δ trace_mul χ hχ (frob p) (ih m hmlt hm hmpos)
      · split
        · rename_i hpm
          -- If p occurs twice, deleting the pair leaves the signature unchanged.
          obtain ⟨r, rfl⟩ := hpm
          have hr : ok r := divclosed _ _ hm (dvd_mul_left r p)
          have hrpos : 0 < r := pos_of_mul_pos_right hmpos (Nat.zero_le p)
          have hrlt : r < p * r := lt_mul_of_one_lt_left hrpos hp.one_lt
          have hpair : χ (frob p) * χ (frob p) = 1 := by
            calc
              _ = χ (frob p) * (χ (frob p))⁻¹ := by rw [hχ]
              _ = 1 := mul_inv_cancel _
          rw [Nat.mul_div_cancel_left _ hp.pos, hsigmul p _ hp hk, hsigmul p _ hp hm,
            ← mul_assoc, hpair, one_mul]
          exact Submodule.smul_mem _ _ (ih r (hrlt.trans hmlt) hr hrpos)
        · exact Submodule.zero_mem _
  -- At the target the empty product is excluded.
  have hle : heckeFiber T χ (sig n) ≤ Submodule.span R (T '' {g | χ g = sig n}) := by
    apply Submodule.span_mono
    rintro x (hx | ⟨h, _⟩)
    · exact hx
    · exact (hsig h).elim
  exact hle (aux n hgood hpos)

#print axioms hecke_span

end PrimeTwists
