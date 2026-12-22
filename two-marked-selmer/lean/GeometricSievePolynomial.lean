import GeometricSieveCount

/-!
# A uniform sieve for fixed polynomial equations

The size bound in the finite counting lemmas follows by polynomial induction,
uniformly over the entire box, with an exponent depending only on the chosen
monic equations. Both the base and the dependent coordinates can be signed.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {σ : Type*} {W U D L d k : ℕ}

private lemma add_bound {x y : ℤ} {m n : ℕ} (hW : 2 ≤ W)
    (hx : x.natAbs ≤ W^m) (hy : y.natAbs ≤ W^n) :
    (x+y).natAbs ≤ W^(max m n+1) := by
  have h : ∀ {u v : ℕ}, u ≤ v → W^u ≤ W^v := fun h => Nat.pow_le_pow_right (by omega) h
  have hx' := hx.trans (h (le_max_left m n))
  have hy' := hy.trans (h (le_max_right m n))
  rw [pow_succ]
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hx' hy').trans ?_)
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ hW

/-- A single growth exponent works for all integral points in all boxes. -/
theorem mvGrowth (P : MvPolynomial σ ℤ) :
    ∃ L : ℕ, ∀ (W : ℕ), 2 ≤ W → ∀ y : σ → ℤ, (∀ j, (y j).natAbs ≤ W) →
      (MvPolynomial.eval y P).natAbs ≤ W^L := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    refine ⟨n.natAbs, fun W hW y _ => ?_⟩
    rw [MvPolynomial.eval_C]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hW _)
  | add f g hf hg =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hg
    refine ⟨max m n + 1, fun W hW y hy => ?_⟩
    rw [map_add]
    exact add_bound hW (hm W hW y hy) (hn W hW y hy)
  | mul_X f j hf =>
    obtain ⟨m,hm⟩ := hf
    refine ⟨m+1, fun W hW y hy => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Int.natAbs_mul, pow_succ]
    exact Nat.mul_le_mul (hm W hW y hy) (hy j)

/-- Integral specialization in the base followed by evaluation in the fibre. -/
theorem fibreGrowth (P : (MvPolynomial σ ℤ)[X]) :
    ∃ L : ℕ, ∀ (W : ℕ), 2 ≤ W → ∀ y : σ → ℤ, (∀ j, (y j).natAbs ≤ W) →
      ∀ z : ℤ, z.natAbs ≤ W → ((P.map (MvPolynomial.eval y)).eval z).natAbs ≤ W^L := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨m,hm⟩ := mvGrowth a
    refine ⟨m+n, fun W hW y hy z hz => ?_⟩
    rw [map_monomial, eval_monomial, Int.natAbs_mul, Int.natAbs_pow, pow_add]
    exact Nat.mul_le_mul (hm W hW y hy) (Nat.pow_le_pow_left hz _)
  | add f g hf hg =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hg
    refine ⟨max m n + 1, fun W hW y hy z hz => ?_⟩
    rw [Polynomial.map_add, eval_add]
    exact add_bound hW (hm W hW y hy z hz) (hn W hW y hy z hz)

theorem fibreFamilyGrowth (P : Fin k → (MvPolynomial σ ℤ)[X]) :
    ∃ L : ℕ, ∀ (W : ℕ), 2 ≤ W → ∀ y : σ → ℤ, (∀ j, (y j).natAbs ≤ W) →
      ∀ i : Fin k, ∀ z : ℤ, z.natAbs ≤ W →
        (((P i).map (MvPolynomial.eval y)).eval z).natAbs ≤ W^L := by
  choose l hl using fun i => fibreGrowth (P i)
  refine ⟨univ.sup l, fun W hW y hy i z hz => ?_⟩
  exact (hl i W hW y hy z hz).trans
    (Nat.pow_le_pow_right (by omega) (le_sup (mem_univ i)))

def baseBox (d U : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(U:ℤ)) (U:ℤ)

lemma mem_baseBox {y : Fin d → ℤ} :
    y ∈ baseBox d U ↔ ∀ j, (y j).natAbs ≤ U := by
  simp only [baseBox, Fintype.mem_piFinset, mem_Icc]
  exact forall_congr' fun _ => by omega

lemma card_baseBox (d U : ℕ) : (baseBox d U).card = (2*U+1)^d := by
  have h : ((U:ℤ) + 1 + (U:ℤ)).toNat = 2 * U + 1 := by omega
  simp [baseBox, Fintype.card_piFinset, Int.card_Icc, h]


/-- Uniform projected geometric sieve in a signed integral box. Both
    constants are chosen before the side length and prime cutoff.
    The equations are independent of the cutoff and the points. -/
theorem fixedSieve (P : Fin k → (MvPolynomial (Fin d) ℤ)[X])
    (hP : ∀ i, (P i).Monic) (hk : 2 ≤ k) :
    ∃ D L : ℕ, ∀ (U M : ℕ), 0 < U → 0 < M →
      ∀ {α : Type*} (s : Finset α) (b : α → Fin d → ℤ) (z : α → Fin k → ℤ),
      Set.InjOn (fun x => (b x,z x)) ↑s →
      (∀ x ∈ s, (∀ j, (b x j).natAbs ≤ U) ∧ (∀ i, (z x i).natAbs ≤ U) ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧
        ∀ i, p ∣ (((P i).map (MvPolynomial.eval (b x))).eval (z x i)).natAbs) →
      (s.card:ℝ) ≤ ((2 * U + 1:ℕ):ℝ)^d *
        ((2 * D * ((2 * U + 1:ℕ):ℝ))^k / (M:ℝ)^(k-1) +
        (D:ℝ)^k * (1 + k * ((2 * U + 1:ℕ):ℝ) * L)) := by
  obtain ⟨L, hL⟩ := fibreFamilyGrowth P
  let D := univ.sup fun i => (P i).natDegree
  refine ⟨D, L, ?_⟩
  intro U M hU hM α s b z hinj hs
  let w := 2*U+1
  let g := fun x i => (z x i + U).toNat
  have hW : 2 ≤ w := by unfold w; omega
  have hlo : ∀ x ∈ s, ∀ i, -(U:ℤ) + g x i = z x i := by
    intro x hx i
    have h := (hs x hx).2.1 i
    unfold g
    omega
  let f := fun y i => (P i).map (MvPolynomial.eval y)
  have h := geometricSieve (baseBox d U) (-(U:ℤ)) f s b g hM hW hk
    (fun y _ i => (hP i).map _) (D:=D) (L:=L)
    (fun _ _ i => natDegree_map_le.trans (le_sup (f:=fun j => (P j).natDegree) (mem_univ i)))
  rw [card_baseBox, Nat.cast_pow] at h
  apply h
  · intro y hy i v hv
    have hv' := mem_range.mp hv
    apply hL w hW y (fun j => (mem_baseBox.mp hy j).trans (by unfold w; omega)) i
    unfold w at *
    omega
  · intro x hx y hy hxy
    obtain ⟨hb, hz⟩ := Prod.ext_iff.mp hxy
    refine hinj hx hy (Prod.ext hb ?_)
    funext i
    change z x i = z y i
    change g x = g y at hz
    rw [← hlo x hx, ← hlo y hy, hz]
  · intro x hx
    obtain ⟨hb, hz, p, hp, hpM, hdiv⟩ := hs x hx
    refine ⟨mem_baseBox.mpr hb, fun i => ?_, p, hp, hpM, fun i => ?_⟩
    · have hi := hz i
      unfold g w
      omega
    · rw [hlo x hx]
      exact hdiv i

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.fixedSieve
