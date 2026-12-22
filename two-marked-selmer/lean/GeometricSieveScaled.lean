import GeometricSieveDirection

/-!
# Integrality after a fixed integer scaling

A triangular projection may be chosen over the integers without assuming
that the leading coefficients are units. In the induction each variable
becomes integral over the final base after multiplication by a nonzero
integer. Here we show how to pass through a polynomial equation when
all its coefficients have this property and its leading coefficient is
a nonzero rational integer.
-/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {A : Type*} [CommRing A] {T : Subalgebra ℤ A} {x y : A}

def Scaled (T : Subalgebra ℤ A) (x : A) : Prop :=
  ∃ c : ℤ, c ≠ 0 ∧ IsIntegral T ((c:A)*x)

lemma scaled_of_integral (h : IsIntegral T x) : Scaled T x :=
  ⟨1, one_ne_zero, by simpa⟩

lemma Scaled.add (hx : Scaled T x) (hy : Scaled T y) : Scaled T (x+y) := by
  obtain ⟨c,hc,ic⟩ := hx
  obtain ⟨d,hd,id'⟩ := hy
  refine ⟨c*d, mul_ne_zero hc hd, ?_⟩
  rw [Int.cast_mul, show (c:A)*d*(x+y) = d*(c*x) + c*(d*y) by ring]
  exact ((isIntegral_intCast d).mul ic).add ((isIntegral_intCast c).mul id')

lemma Scaled.mul (hx : Scaled T x) (hy : Scaled T y) : Scaled T (x*y) := by
  obtain ⟨c,hc,ic⟩ := hx
  obtain ⟨d,hd,id'⟩ := hy
  refine ⟨c*d, mul_ne_zero hc hd, ?_⟩
  rw [Int.cast_mul, mul_mul_mul_comm]
  exact ic.mul id'

lemma scaled_int (T : Subalgebra ℤ A) (n : ℤ) : Scaled T (n:A) :=
  scaled_of_integral (isIntegral_intCast n)

lemma scaled_adjoin {σ : Type*} (w : σ → A) (hw : ∀ i, Scaled T (w i))
    (x : A) (hx : x ∈ Algebra.adjoin ℤ (Set.range w)) : Scaled T x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact hw i
  | algebraMap n => exact scaled_int _ n
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

private lemma commonScalar (p : A[X]) (h : ∀ i, Scaled T (p.coeff i)) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ i, IsIntegral T ((c:A)*p.coeff i) := by
  choose d hd hc using h
  refine ⟨∏ i ∈ p.support, d i, prod_ne_zero_iff.mpr (fun i _ => hd i), ?_⟩
  intro i
  by_cases hi : i ∈ p.support
  · obtain ⟨e, he⟩ := dvd_prod_of_mem d hi
    rw [he, Int.cast_mul, mul_comm (d i : A), mul_assoc]
    exact (isIntegral_intCast e).mul (hc i)
  rw [notMem_support_iff.mp hi, mul_zero]
  exact isIntegral_zero

/-- Clear the coefficients before taking the transitive closure. -/
theorem scaled_root {p : A[X]} {n : ℕ} {h : ℤ}
    (hc : ∀ i, Scaled T (p.coeff i)) (hx : p.eval x = 0)
    (hd : p.natDegree ≤ n) (ht : p.coeff n = h) (hh : h ≠ 0) : Scaled T x := by
  obtain ⟨c,hc',hcoeff⟩ := commonScalar p hc
  let φ := algebraMap (integralClosure T A) A
  have hf : Function.Injective φ := Subtype.val_injective
  let q := C (c:A) * p
  have hl : q ∈ lifts φ := by
    apply (lifts_iff_coeff_lifts q).mpr
    intro i
    unfold q
    rw [coeff_C_mul]
    exact ⟨⟨_, (mem_integralClosure_iff T A).mpr (hcoeff i)⟩, rfl⟩
  obtain ⟨P,hP⟩ := (mem_lifts _).mp hl
  have hr : P.eval₂ φ x = 0 := by
    rw [eval₂_eq_eval_map, hP, show q = _ from rfl, eval_mul, hx, mul_zero]
  have hh' : c*h ≠ 0 := mul_ne_zero hc' hh
  by_cases hch : ((c*h:ℤ):A) = 0
  · exact ⟨c*h,hh', by rw [hch, zero_mul]; exact isIntegral_zero⟩
  have hcq : q.coeff n = ((c*h:ℤ):A) := by
    unfold q
    rw [coeff_C_mul, ht, Int.cast_mul]
  have ht' : φ P.leadingCoeff = ((c*h:ℤ):A) := by
    rw [← leadingCoeff_map_of_injective hf, hP, leadingCoeff,
        natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans hd)
          (hcq.trans_ne hch)]
    exact hcq
  have hint : IsIntegral (integralClosure T A) (φ P.leadingCoeff * x) :=
    RingHom.isIntegralElem_leadingCoeff_mul φ P x hr
  rw [ht'] at hint
  exact ⟨c*h, hh', isIntegral_trans _ hint⟩

/-- One step of linear normalization. The integer direction is chosen
    before the subalgebra T, which will be produced by induction. -/
theorem shearStep {n : ℕ} (u : Fin (n+1) → A)
    {P : MvPolynomial (Fin (n+1)) ℤ} (hp : P ≠ 0)
    (hu : MvPolynomial.aeval u P = 0) :
    ∃ v : Fin (n+1) → ℤ, v 0 = 1 ∧ ∀ T : Subalgebra ℤ A,
      (∀ j : Fin n, Scaled T (u j.succ - (v j.succ : A)*u 0)) → Scaled T (u 0) := by
  obtain ⟨v,hv,hv'⟩ := chooseDirection hp
  refine ⟨v,hv,?_⟩
  intro T hs
  let w := fun i => u i - (v i:A) * u 0
  have hw : ∀ i, Scaled T (w i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact scaled_of_integral (by simp [w,hv]; exact isIntegral_zero)
    | succ j => exact hs j
  let B := Algebra.adjoin ℤ (Set.range w)
  let φ := algebraMap B A
  let y := fun i => (⟨w i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B)
  let p := MvPolynomial.eval₂Hom (C.comp (Int.castRingHom B)) (affine v y) P
  have htop := lineTop v y P
  refine scaled_root (p:=p.map φ) (n:=P.totalDegree)
    (fun i => ?_) ?_ (natDegree_map_le.trans htop.1) ?_ hv'
  · rw [coeff_map]
    exact scaled_adjoin w hw _ (p.coeff i).property
  · let ψ := (eval₂RingHom φ (u 0)).comp
      (MvPolynomial.eval₂Hom (C.comp (Int.castRingHom B)) (affine v y))
    have he : ψ = (MvPolynomial.aeval u).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change eval₂ φ (u 0) (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C a)) =
          MvPolynomial.aeval u (MvPolynomial.C a)
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, eval₂_C, MvPolynomial.aeval_C]
        simp
      intro i
      change eval₂ φ (u 0) (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)) =
        MvPolynomial.aeval u (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
      unfold affine
      rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eval₂_C, map_intCast]
      change (v i:A) * u 0 + w i = u i
      exact add_sub_cancel _ _
    rw [← eval₂_eq_eval_map]
    exact (DFunLike.congr_fun he P).trans hu
  · rw [coeff_map]
    exact (congrArg φ htop.2).trans (map_intCast φ _)

end TwoMarked.GeometricSieve
#print axioms TwoMarked.GeometricSieve.shearStep
