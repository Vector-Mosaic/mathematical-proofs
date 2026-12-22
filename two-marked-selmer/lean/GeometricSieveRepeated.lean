import GeometricSieveNormalization

/-!
# A codimension-two sieve from a single squarefree pencil

For P(y,X) of fixed positive degree with nonzero constant leading
coefficient, one good specialization of Res(P,P') guarantees a nonzero
relation in y on the simultaneous zero locus. One further integral shear
therefore produces a finite projection of codimension two.
-/

noncomputable section
open Finset Polynomial
open scoped Classical
namespace TwoMarked.GeometricSieve

variable {n d m : ℕ} {A : Type} [CommRing A]

def unitRow (j : Fin n) (i : Fin n) : ℤ := if j = i then 1 else 0

lemma linear_unit (j : Fin n) : linear (unitRow j) = MvPolynomial.X j := by
  simp [linear,unitRow]

def rest (d : ℕ) (j : Fin (d+1)) : Fin (d+2) → ℤ := unitRow j.succ

def shearRows (v : Fin (d+1) → ℤ) (j : Fin d) (l : Fin (d+2)) : ℤ :=
  rest d j.succ l - v j.succ * rest d 0 l

def twoRows (d : ℕ) (c e : ℤ) : Fin 2 → Fin (d+2) → ℤ :=
  ![fun j => c * unitRow 0 j, fun j => e * rest d 0 j]

lemma linear_shear (v : Fin (d+1) → ℤ) (j : Fin d) :
    linear (shearRows v j) = linear (rest d j.succ) - v j.succ * linear (rest d 0) := by
  simp [linear, shearRows, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

lemma linear_twoRows₀ (d : ℕ) (c e : ℤ) :
    linear (twoRows d c e 0) = c * linear (unitRow (n:=d+2) 0) := by
  simp [linear,twoRows,mul_sum,mul_assoc]

lemma linear_twoRows₁ (d : ℕ) (c e : ℤ) :
    linear (twoRows d c e 1) = e * linear (rest d 0) := by
  simp [linear,twoRows,mul_sum,mul_assoc]

lemma pair_injective (v : Fin (d+1) → ℤ) {c e : ℤ} (hc : c ≠ 0) (he : e ≠ 0) :
    Function.Injective (fun x => (coords (shearRows v) x, coords (twoRows d c e) x)) := by
  intro x y h
  have h₀ := congrFun (congrArg Prod.snd h) (0 : Fin 2)
  have h₁ := congrFun (congrArg Prod.snd h) (1 : Fin 2)
  simp only [coords, linear_twoRows₀, linear_twoRows₁, rest, map_mul, linear_unit,
    MvPolynomial.eval_X, map_intCast, Int.cast_id] at h₀ h₁
  have hy := mul_left_cancel₀ he h₁
  funext i
  cases i using Fin.cases with
  | zero => exact mul_left_cancel₀ hc h₀
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hy
    | succ j =>
      have hj := congrFun (congrArg Prod.fst h) j
      simp only [coords, linear_shear, map_sub, map_mul, rest, linear_unit, MvPolynomial.eval_X,
        map_intCast, hy] at hj
      exact sub_left_injective hj

lemma pair_normalization
    (φ : MvPolynomial (Fin (d+2)) ℤ →+* A)
    {F : MvPolynomial (Fin (d+1)) ℤ} (hne : F ≠ 0)
    (hf : MvPolynomial.aeval (values φ (rest d)) F = 0)
    (h₀ : ∀ T : Subalgebra ℤ A, (∀ i, Scaled T (values φ (rest d) i)) →
      Scaled T (φ (linear (unitRow 0)))) :
    ∃ (b : Fin d → Fin (d+2) → ℤ) (z : Fin 2 → Fin (d+2) → ℤ)
      (P : Fin 2 → (MvPolynomial (Fin d) ℤ)[X]),
      Function.Injective (fun x => (coords b x, coords z x)) ∧
      (∀ i, (P i).Monic) ∧ ∀ i, φ (liftEquation b (z i) (P i)) = 0 := by
  let u := values φ (rest d)
  obtain ⟨v,_,hs⟩ := shearStep u hne hf
  let b := shearRows v
  let T := Algebra.adjoin ℤ (Set.range (values φ b))
  have hw : ∀ j : Fin d, Scaled T (u j.succ - (v j.succ : A) * u 0) := by
    intro j
    have hm : IsIntegral T (values φ b j) :=
      isIntegral_algebraMap (R:=T) (A:=A)
        (x:=⟨values φ b j, Algebra.subset_adjoin (Set.mem_range_self j)⟩)
    unfold values b at hm
    rw [linear_shear, map_sub, map_mul, map_intCast] at hm
    exact scaled_of_integral hm
  have hu := hs T hw
  have hall : ∀ i, Scaled T (u i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hu
    | succ j =>
      have h := (hw j).add ((scaled_int T (v j.succ)).mul hu)
      rwa [sub_add_cancel] at h
  obtain ⟨c,hc,hc'⟩ := h₀ T hall
  obtain ⟨e,he,he'⟩ := hu
  let z := twoRows d c e
  have hi : ∀ i, IsIntegral T (φ (linear (z i))) := by
    intro i
    fin_cases i
    · change IsIntegral T (φ (linear (twoRows d c e 0)))
      rw [linear_twoRows₀, map_mul, map_intCast]
      exact hc'
    change IsIntegral T (φ (linear (twoRows d c e 1)))
    rw [linear_twoRows₁, map_mul, map_intCast]
    exact he'
  choose P hm heq using fun i => monicLift φ b (z i) (hi i)
  exact ⟨b,z,P,pair_injective v hc he,hm,heq⟩

def inAllVariables (P : (MvPolynomial (Fin (d+1)) ℤ)[X]) : MvPolynomial (Fin (d+2)) ℤ :=
  liftEquation (rest d) (unitRow 0) P

lemma inAllVariables_map (P : (MvPolynomial (Fin (d+1)) ℤ)[X])
    (φ : MvPolynomial (Fin (d+2)) ℤ →+* A) :
    φ (inAllVariables P) = (P.map (MvPolynomial.aeval (values φ (rest d))).toRingHom).eval
      (φ (linear (unitRow 0))) := by
  let f := MvPolynomial.eval₂Hom (MvPolynomial.C (R:=ℤ)) (fun j => linear (rest d j))
  have he : φ.comp f = (MvPolynomial.aeval (R:=ℤ) (values φ (rest d))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change φ (f (MvPolynomial.C a)) = MvPolynomial.aeval (values φ (rest d)) (MvPolynomial.C a)
      unfold f
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      simp
    intro j
    change φ (f (MvPolynomial.X j)) = MvPolynomial.aeval (values φ (rest d)) (MvPolynomial.X j)
    unfold f
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    rfl
  unfold inAllVariables liftEquation
  rw [← eval_map_apply, Polynomial.map_map, he]

lemma inAllVariables_eval (P : (MvPolynomial (Fin (d+1)) ℤ)[X]) (x : Fin (d+2) → ℤ) :
    MvPolynomial.eval x (inAllVariables P) =
      (P.map (MvPolynomial.eval fun j : Fin (d+1) => x j.succ)).eval (x 0) := by
  have h := eval_liftEquation (rest d) (fun _ : Fin 1 => unitRow 0) 0 P x
  have h₁ : coords (rest d) x = (fun j => x j.succ) := by
    funext j
    rw [coords,rest,linear_unit,MvPolynomial.eval_X]
  rw [h₁] at h
  rw [coords,linear_unit,MvPolynomial.eval_X] at h
  exact h

def crit (P : (MvPolynomial (Fin (d+1)) ℤ)[X]) : Set (MvPolynomial (Fin (d+2)) ℤ) :=
  {inAllVariables P, inAllVariables (derivative P)}

theorem repeated_normalization (P : (MvPolynomial (Fin (d+1)) ℤ)[X]) {c : ℤ}
    (hm : 0 < m) (hd : P.natDegree ≤ m) (hc : P.coeff m = c) (hc' : c ≠ 0)
    (hr : P.resultant (derivative P) m (m-1) ≠ 0) :
    ∃ (b : Fin d → Fin (d+2) → ℤ) (z : Fin 2 → Fin (d+2) → ℤ)
      (Q : Fin 2 → (MvPolynomial (Fin d) ℤ)[X]),
      Function.Injective (fun x => (coords b x, coords z x)) ∧
      (∀ i, (Q i).Monic) ∧ ∀ i, liftEquation b (z i) (Q i) ∈ Ideal.span (crit P) := by
  let I := Ideal.span (crit P)
  let φ := Ideal.Quotient.mk I
  let t := φ (linear (unitRow 0))
  let u := values φ (rest d)
  let ψ := (MvPolynomial.aeval (R:=ℤ) u).toRingHom
  have hf : (P.map ψ).eval t = 0 := by
    rw [show (P.map ψ).eval t = _ from (inAllVariables_map P φ).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hg : ((derivative P).map ψ).eval t = 0 := by
    rw [show ((derivative P).map ψ).eval t = _ from (inAllVariables_map (derivative P) φ).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hres : MvPolynomial.aeval u (P.resultant (derivative P) m (m-1)) = 0 := by
    obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) hd
      ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right hd 1)) (Or.inl hm.ne')
    have e := congrArg (fun Q => (Polynomial.map ψ Q).eval t) he
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C,
      hf, hg, zero_mul, add_zero] at e
    exact e.symm
  have hscaled : ∀ T : Subalgebra ℤ _, (∀ i, Scaled T (u i)) → Scaled T t := by
    intro T hs
    refine scaled_root ?_ hf (natDegree_map_le.trans hd) ?_ hc'
    · intro i
      rw [coeff_map]
      exact scaled_adjoin u hs _ ((Algebra.adjoin_range_eq_range_aeval ℤ u).symm.le
        (show ψ (P.coeff i) ∈ (MvPolynomial.aeval (R:=ℤ) u).range from ⟨_,rfl⟩))
    rw [coeff_map, hc, map_intCast]
  obtain ⟨b,z,Q,hi,hQ,he⟩ := pair_normalization φ hr hres hscaled
  exact ⟨b,z,Q,hi,hQ, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (he i)⟩

theorem repeated_sieve (P : (MvPolynomial (Fin (d+1)) ℤ)[X]) {c : ℤ}
    (hm : 0 < m) (hd : P.natDegree ≤ m) (hc : P.coeff m = c) (hc' : c ≠ 0)
    (hr : P.resultant (derivative P) m (m-1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ U M : ℕ, 0 < U → 0 < M →
      ∀ s : Finset (Fin (d+2) → ℤ), (∀ x ∈ s, (∀ j, (x j).natAbs ≤ U) ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ Q ∈ crit P, p ∣ (MvPolynomial.eval x Q).natAbs) →
      (s.card:ℝ) ≤ C * ((U:ℝ)^(d+2) / (M:ℝ) + (U:ℝ)^(d+1)) := by
  obtain ⟨b,z,Q,hi,hQ,he⟩ := repeated_normalization P hm hd hc hc' hr
  have h := sieveOfProjection (crit P) b z Q hi le_rfl hQ (c:=1) one_ne_zero fun i =>
    ⟨1, by simpa only [map_one, one_mul, pow_one] using he i⟩
  obtain ⟨C,hC,h'⟩ := h
  refine ⟨C,hC,?_⟩
  intro U M hU hM s hs
  simpa only [show (2:ℕ)-1=1 by rfl, pow_one] using h' U M hU hM s hs

end TwoMarked.GeometricSieve
#print axioms TwoMarked.GeometricSieve.repeated_sieve
