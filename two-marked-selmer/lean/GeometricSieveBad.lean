import GeometricSieveDegree
import GeometricSieveRepeated

/-!
# The singular discriminant locus for four binary slots

Use the fixed direction of the squarefree pencil and the other fifteen
entries as coordinates, subtracting a multiple of this direction so the
upper left entry of the base is zero. A vanishing differential implies a
vanishing derivative on this particular line. The repeated-root sieve
therefore applies without any geometric dimension hypothesis.
-/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace TwoMarked.GeometricSieve

open Orbit SingularFlags

variable {R S : Type} [CommRing R] [CommRing S]

def entry : (Fin 4 × Fin 4) ≃ Fin 16 := finProdFinEquiv

def base (w : Fin 15 → R) : Mat R :=
  Matrix.of fun i j => Fin.cons (α:=fun _ => R) 0 w (entry (i,j))

def tailEntries (B : Mat R) (j : Fin 15) : R :=
  let u := entry.symm j.succ
  B u.1 u.2

lemma base_tail (B : Mat R) (hb : B 0 0 = 0) : base (tailEntries B) = B := by
  suffices h : ∀ u : Fin 4 × Fin 4,
      Fin.cons (α:=fun _ => R) 0 (tailEntries B) (entry u) = B u.1 u.2 from
    Matrix.ext fun i j => h (i,j)
  intro u
  obtain ⟨k, rfl⟩ := entry.symm.surjective u
  rw [Equiv.apply_symm_apply]
  cases k using Fin.cases with
  | zero => exact hb.symm
  | succ i => rfl

lemma base_map (w : Fin 15 → R) (φ : R →+* S) :
    φ.mapMatrix (base w) = base (fun j => φ (w j)) := by
  apply Matrix.ext
  intro i j
  change φ (Fin.cons (α:=fun _ => R) 0 w (entry (i,j))) =
    Fin.cons (α:=fun _ => S) 0 (fun l => φ (w l)) (entry (i,j))
  cases entry (i,j) using Fin.cases with
  | zero => exact map_zero φ
  | succ k => rfl

def family : (MvPolynomial (Fin 15) ℤ)[X] := pencil (base MvPolynomial.X) (direction _)

lemma family_map (w : Fin 15 → R) :
    family.map (MvPolynomial.eval₂Hom (Int.castRingHom R) w) =
      pencil (base w) (direction R) := by
  rw [family, pencil_map, base_map, direction_map]
  simp only [MvPolynomial.eval₂Hom_X']

theorem family_resultant : family.resultant (derivative family) 24 23 ≠ 0 := by
  intro h
  let w := tailEntries (offset (ZMod 5))
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 5)) w
  have h' := congrArg φ h
  rw [map_zero, ← resultant_map_map, ← derivative_map] at h'
  unfold φ w at h'
  rw [family_map, base_tail _ (by rfl)] at h'
  exact testPencil h'

lemma family_top : family.natDegree ≤ 24 ∧ family.coeff 24 = ((860672:ℤ):MvPolynomial (Fin 15) ℤ) :=
  ⟨(pencil_degree _ _).1, (pencil_degree _ _).2.trans (by rw [direction_disc]; norm_num)⟩

lemma pencil_eval (A D : Mat R) (x : R) :
    (pencil A D).eval x = delta (A + x • D) := by
  change evalRingHom x (delta _) = _
  rw [map_delta]
  congr 1
  apply Matrix.ext
  intro i j
  change (C (A i j) + X*C (D i j)).eval x = A i j + x * D i j
  rw [eval_add, eval_C, eval_mul, eval_X, eval_C]

lemma pencil_translate (B D : Mat R) (x : R) :
    pencil (B + x • D) D = (pencil B D).comp (X+C x) := by
  rw [Polynomial.comp, eval₂_eq_eval_map, pencil_map, pencil_eval, pencil]
  congr 1
  apply Matrix.ext
  intro i j
  change C (B i j + x * D i j) + X*C (D i j) =
    C (B i j) + (X+C x)*C (D i j)
  rw [map_add,map_mul]
  ring

lemma pencil_derivative (B D : Mat R) (x : R) :
    (derivative (pencil B D)).eval x = tangent (B + x • D) D := by
  rw [tangent_eq]
  change _ = (derivative (pencil (B + x • D) D)).eval 0
  rw [pencil_translate, derivative_comp, derivative_X_add_C, one_mul,
    eval_comp, eval_add, eval_X, eval_C, zero_add]

def normalize (B : Mat ℤ) : Mat ℤ := B - B 0 0 • direction ℤ

def encode (B : Mat ℤ) : Fin 16 → ℤ :=
  Fin.cons (B 0 0) (tailEntries (normalize B))

lemma base_encode (B : Mat ℤ) :
    base (fun i : Fin 15 => encode B i.succ) = normalize B :=
  base_tail (normalize B) (by simp [normalize,direction])

lemma recover (B : Mat ℤ) :
    base (fun i : Fin 15 => encode B i.succ) + encode B 0 • direction ℤ = B := by
  rw [base_encode]
  exact sub_add_cancel _ _

theorem encode_injective : Function.Injective encode := by
  intro B D he
  have h := recover B
  rw [he, recover] at h
  exact h.symm

lemma direction_bound (i j : Fin 4) : (direction ℤ i j).natAbs ≤ 2 := by
  fin_cases i <;> fin_cases j <;> decide

lemma encode_bound {B : Mat ℤ} {U : ℕ} (hu : ∀ i j, (B i j).natAbs ≤ U)
    (l : Fin 16) : (encode B l).natAbs ≤ 3*U := by
  cases l using Fin.cases with
  | zero => exact (hu 0 0).trans (by omega)
  | succ a =>
    have h (i j : Fin 4) : (normalize B i j).natAbs ≤ 3*U := by
      simp only [normalize,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_eq_add_neg]
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_neg, Int.natAbs_mul]
      exact (Nat.add_le_add (hu i j) (Nat.mul_le_mul (hu 0 0) (direction_bound i j))).trans (by omega)
    exact h _ _

lemma encode_eval (B : Mat ℤ) :
    MvPolynomial.eval (encode B) (inAllVariables (d:=14) family) = delta B ∧
    MvPolynomial.eval (encode B) (inAllVariables (d:=14) (derivative family)) =
      tangent B (direction ℤ) := by
  let w := fun i : Fin 15 => encode B i.succ
  have h : family.map (MvPolynomial.eval w) = pencil (base w) (direction ℤ) := by
    rw [family, pencil_map, base_map, direction_map]
    simp only [MvPolynomial.eval_X]
  rw [inAllVariables_eval, inAllVariables_eval, ← derivative_map, h, pencil_eval, pencil_derivative]
  unfold w
  rw [recover]
  exact ⟨rfl,rfl⟩

lemma tangent_map (φ : R →+* S) (B D : Mat R) :
    φ (tangent B D) = tangent (φ.mapMatrix B) (φ.mapMatrix D) := by
  simpa only [map_delta, map_add, map_zero, zero_smul, add_zero,
    ← derivative_map, pencil_map, pencil_derivative] using
    (eval_map_apply (p:=derivative (pencil B D)) φ 0).symm

/-- The whole singular locus of the degree-24 tensor discriminant. -/
def Exceptional (B : Mat R) : Prop := delta B = 0 ∧ ¬ Smooth B

lemma exceptional_equations {B : Mat ℤ} {p : ℕ}
    (h : Exceptional ((Int.castRingHom (ZMod p)).mapMatrix B)) :
    ∀ Q ∈ crit (d:=14) family, p ∣ (MvPolynomial.eval (encode B) Q).natAbs := by
  intro Q hQ
  let φ := Int.castRingHom (ZMod p)
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change φ _ = 0
  rcases Set.mem_insert_iff.mp hQ with rfl | hQ
  · rw [(encode_eval B).1, map_delta]
    exact h.1
  obtain rfl := Set.mem_singleton_iff.mp hQ
  rw [(encode_eval B).2, tangent_map]
  exact by_contra fun hn => h.2 ⟨h.1, _, hn⟩

/-- The large-prime exceptional locus estimate of Section 5, for the
    actual tensor with no remaining projection, codimension, discriminant
    or algebraic geometry hypotheses. -/
theorem exceptional_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ U M : ℕ, 0 < U → 0 < M →
      ∀ s : Finset (Mat ℤ), (∀ B ∈ s, (∀ i j, (B i j).natAbs ≤ U) ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ Exceptional ((Int.castRingHom (ZMod p)).mapMatrix B)) →
      (s.card:ℝ) ≤ C * ((U:ℝ)^16 / (M:ℝ) + (U:ℝ)^15) := by
  obtain ⟨C,hC,h⟩ := repeated_sieve (d:=14) family (m:=24) (c:=860672) (by decide)
    family_top.1 family_top.2 (by decide) family_resultant
  refine ⟨C*3^16, by positivity, ?_⟩
  intro U M hU hM s hs
  have hi : ∀ x ∈ s.image encode, (∀ j, (x j).natAbs ≤ 3*U) ∧
      ∃ p : ℕ, p.Prime ∧ M < p ∧
        ∀ Q ∈ crit (d:=14) family, p ∣ (MvPolynomial.eval x Q).natAbs := by
    intro x hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,p,hp,hm,he⟩ := hs B hB
    exact ⟨encode_bound hu,p,hp,hm,exceptional_equations he⟩
  have hb := h (3*U) M (by omega) hM _ hi
  rw [card_image_of_injective _ encode_injective, Nat.cast_mul, Nat.cast_ofNat] at hb
  refine hb.trans ?_
  change C * ((3 * (U:ℝ))^16 / M + (3 * (U:ℝ))^15) ≤ _
  rw [mul_pow,mul_pow,mul_assoc C,mul_add (3^16:ℝ),← mul_div_assoc]
  gcongr <;> norm_num

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.exceptional_sieve
