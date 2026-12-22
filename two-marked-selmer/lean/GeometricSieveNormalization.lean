import GeometricSieveProjection
import GeometricSieveScaled

/-!
# Linear normalization for a box sieve

The input is a quotient of the integral polynomial
ring, with transcendence degree at most d. At each step algebraic
dependence produces a relation, and a shear sets aside one variable.
The original tuple is recovered injectively on integer points. Each
variable set aside becomes integral over the final d coordinates upon
a fixed integer scaling. No nonlinear change of the box is needed.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {n d k : ℕ}

private def along (a b : Fin n → ℤ) (v : ℤ) (j : Fin n) : ℤ :=
  a j - v * b j

private def scale (a : Fin n → ℤ) (c : ℤ) (j : Fin n) : ℤ :=
  c * a j

variable {A : Type} [CommRing A]

def values (φ : MvPolynomial (Fin n) ℤ →+* A)
    (a : Fin d → Fin n → ℤ) (i : Fin d) : A := φ (linear (a i))

private lemma linear_along (a b : Fin n → ℤ) (v : ℤ) :
    linear (along a b v) = linear a - v * linear b := by
  simp only [linear, along, map_sub, map_mul, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
  simp

private lemma linear_scale (a : Fin n → ℤ) (v : ℤ) :
    linear (scale a v) = v * linear a := by
  simp only [linear, scale, map_mul, mul_sum, mul_assoc]
  simp

theorem dependence (u : Fin (d+k+1) → A) (h : Algebra.trdeg ℤ A ≤ d) :
    ∃ P : MvPolynomial (Fin (d+k+1)) ℤ, P ≠ 0 ∧ MvPolynomial.aeval u P = 0 := by
  by_contra! hn
  have hi : AlgebraicIndependent ℤ u := algebraicIndependent_iff.mpr fun p hp =>
    by_contra fun hne => hn p hne hp
  have ht := hi.cardinalMk_le_trdeg.trans h
  rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at ht
  omega

/-- Each step records the discarded coordinate after rescaling, together
    with the linear recoverability of all original coordinates. -/
theorem triangular (φ : MvPolynomial (Fin n) ℤ →+* A)
    (h : Algebra.trdeg ℤ A ≤ d) (a : Fin (d+k) → Fin n → ℤ) :
    ∃ (b : Fin d → Fin n → ℤ) (z : Fin k → Fin n → ℤ),
      let T := Algebra.adjoin ℤ (Set.range (values φ b))
      (∀ i, IsIntegral T (values φ z i)) ∧
      (∀ j, Scaled T (values φ a j)) ∧
      ∀ x y, coords b x = coords b y → coords z x = coords z y → coords a x = coords a y := by
  induction k with
  | zero =>
    refine ⟨a, Fin.elim0, fun i => Fin.elim0 i, ?_, fun _ _ hb _ => hb⟩
    intro i
    let t := Algebra.adjoin ℤ (Set.range (values φ a))
    let v := (⟨values φ a i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : t)
    exact scaled_of_integral (isIntegral_algebraMap (R:=t) (A:=A) (x:=v))
  | succ k ih =>
    let u : Fin (d+k+1) → A := values φ a
    obtain ⟨P, hP, hu⟩ := dependence u h
    obtain ⟨v, _, hstep⟩ := shearStep u hP hu
    let a' : Fin (d+k) → Fin n → ℤ := fun i => along (a i.succ) (a 0) (v i.succ)
    obtain ⟨b,z,hz,ha,hrec⟩ := ih a'
    let T := Algebra.adjoin ℤ (Set.range (values φ b))
    have h₀ : Scaled T (u 0) := by
      apply hstep
      intro j
      have hj := ha j
      unfold values a' at hj
      rw [linear_along, map_sub, map_mul, map_intCast] at hj
      exact hj
    obtain ⟨c,hc,hc'⟩ := h₀
    let z' : Fin (k+1) → Fin n → ℤ := Fin.cons (scale (a 0) c) z
    refine ⟨b,z',?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        unfold values z'
        rw [Fin.cons_zero, linear_scale, map_mul, map_intCast]
        exact hc'
      | succ i =>
        unfold values z'
        rw [Fin.cons_succ]
        exact hz i
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨c,hc,hc'⟩
      | succ j =>
        have hj := ha j
        unfold values a' at hj
        rw [linear_along, map_sub, map_mul, map_intCast] at hj
        have hsum := hj.add ((scaled_int T (v j.succ)).mul
          (show Scaled T (φ (linear (a 0))) from ⟨c,hc,hc'⟩))
        rw [sub_add_cancel] at hsum
        exact hsum
    intro x y hb hzz
    have he : MvPolynomial.eval x (linear (a 0)) = MvPolynomial.eval y (linear (a 0)) := by
      have e := congrFun hzz 0
      unfold coords z' at e
      simp only [Fin.cons_zero, linear_scale, map_mul, map_intCast] at e
      exact mul_left_cancel₀ hc e
    have hz' : coords z x = coords z y := by
      funext j
      simpa only [coords, z', Fin.cons_succ] using congrFun hzz j.succ
    have hprev := hrec x y hb hz'
    funext i
    cases i using Fin.cases with
    | zero => exact he
    | succ j =>
      have e := congrFun hprev j
      simp only [coords, a', linear_along, map_mul, map_sub, map_intCast, he] at e
      exact sub_left_injective e

lemma monicLift (φ : MvPolynomial (Fin n) ℤ →+* A) (b : Fin d → Fin n → ℤ)
    (z : Fin n → ℤ)
    (hz : IsIntegral (Algebra.adjoin ℤ (Set.range (values φ b))) (φ (linear z))) :
    ∃ P : (MvPolynomial (Fin d) ℤ)[X], P.Monic ∧ φ (liftEquation b z P) = 0 := by
  let T := Algebra.adjoin ℤ (Set.range (values φ b))
  let ψ := (MvPolynomial.aeval (R:=ℤ) (values φ b)).toRingHom
  obtain ⟨q,hm,hq⟩ := hz
  let f := algebraMap T A
  have hl : q.map f ∈ lifts ψ := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_map]
    have h := (q.coeff i).property
    exact (Algebra.adjoin_range_eq_range_aeval ℤ (values φ b)).le h
  obtain ⟨P,hP,_,hM⟩ := lifts_and_natDegree_eq_and_monic hl (hm.map f)
  refine ⟨P,hM,?_⟩
  let e := MvPolynomial.eval₂Hom (MvPolynomial.C (R:=ℤ)) (fun j => linear (b j))
  have he : φ.comp e = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change φ (e (MvPolynomial.C a)) = MvPolynomial.aeval (values φ b) (MvPolynomial.C a)
      unfold e
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      simp
    intro j
    change φ (e (MvPolynomial.X j)) = MvPolynomial.aeval (values φ b) (MvPolynomial.X j)
    unfold e
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    rfl
  unfold liftEquation
  rw [← eval_map_apply, Polynomial.map_map, he, hP, ← eval₂_eq_eval_map]
  exact hq

/-- Integral Noether normalization with an injective linear change on the
    whole integer lattice. The certificates lie in the given ideal itself. -/
theorem linearNormalization (I : Ideal (MvPolynomial (Fin (d+k)) ℤ))
    (hd : Algebra.trdeg ℤ (MvPolynomial (Fin (d+k)) ℤ ⧸ I) ≤ d) :
    ∃ (b : Fin d → Fin (d+k) → ℤ) (z : Fin k → Fin (d+k) → ℤ)
      (P : Fin k → (MvPolynomial (Fin d) ℤ)[X]),
      Function.Injective (fun x => (coords b x, coords z x)) ∧
      (∀ i, (P i).Monic) ∧ ∀ i, liftEquation b (z i) (P i) ∈ I := by
  let a := fun i j : Fin (d+k) => if i = j then (1:ℤ) else 0
  have ha : ∀ x, coords a x = x := by
    intro x
    funext i
    simp [coords, linear, a]
  obtain ⟨b,z,hz,_,hrec⟩ := triangular (k:=k) (Ideal.Quotient.mk I) hd a
  choose P hP hm using fun i => monicLift (Ideal.Quotient.mk I) b (z i) (hz i)
  refine ⟨b,z,P,?_,hP, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (hm i)⟩
  intro x y he
  have hxy := hrec x y (congrArg Prod.fst he) (congrArg Prod.snd he)
  rwa [ha,ha] at hxy

/-- The sieve with only the dimension bound on the coordinate ring as a
    geometric input. It applies even to points satisfying every defining
    equation exactly, and permits an unbounded choice of prime. -/
theorem sieveOfDimension (S : Set (MvPolynomial (Fin (d+k)) ℤ))
    (hd : Algebra.trdeg ℤ (MvPolynomial (Fin (d+k)) ℤ ⧸ Ideal.span S) ≤ d) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ U M : ℕ, 0 < U → 0 < M →
      ∀ s : Finset (Fin (d+k) → ℤ), (∀ x ∈ s, (∀ j, (x j).natAbs ≤ U) ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ Q ∈ S, p ∣ (MvPolynomial.eval x Q).natAbs) →
      (s.card:ℝ) ≤ C * ((U:ℝ)^(d+k) / (M:ℝ)^(k-1) + (U:ℝ)^(d+1)) := by
  obtain ⟨b,z,P,hi,hP,hc⟩ := linearNormalization (d:=d) (k:=k) (Ideal.span S) hd
  exact sieveOfProjection S b z P hi hk hP (c:=1) one_ne_zero fun i =>
    ⟨1, by simpa only [map_one, one_mul, pow_one] using hc i⟩

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.linearNormalization
#print axioms TwoMarked.GeometricSieve.sieveOfDimension
