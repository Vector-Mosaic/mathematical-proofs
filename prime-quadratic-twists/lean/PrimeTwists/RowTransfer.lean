module

public import PrimeTwists.RowSpectrum
public import PrimeTwists.OrientedTransfer
public import PrimeTwists.Chebotarev
public import PrimeTwists.Attached
public import PrimeTwists.ComplexAdic

@[expose] public section

/-!
# From a complex decomposition into Hecke rows to the integral spectrum

The determinants agree on Frobenius classes away from the modulus. Continuity
and Chebotarev give equality on the entire absolute Galois group. The resulting
integral spectrum is evaluated by the coefficients of the rows at A, taken
in the field. This allows arbitrary denominators at the fixed index.
-/

namespace PrimeTwists

/-- A continuous class function is determined by its values at the chosen
Frobenius lifts outside any finite set of prime divisors. -/
theorem continuous_class_eq_of_frob_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {u v : GQ → X} (hu : Continuous u) (hv : Continuous v)
    (huc : ∀ g h, u (h * g * h⁻¹) = u g) (hvc : ∀ g h, v (h * g * h⁻¹) = v g)
    {M : ℕ} (hM : M ≠ 0)
    (heq : ∀ p : ℕ, p.Prime → p.Coprime M → u (frob p) = v (frob p)) :
    u = v := by
  funext g
  by_contra hg
  let U := {x | u x ≠ v x}
  have hopen : IsOpen U := (isClosed_eq hu hv).isOpen_compl
  have hstab : ∀ x y : GQ, x ∈ U → y * x * y⁻¹ ∈ U := by
    intro x y hx
    change u (y * x * y⁻¹) ≠ v (y * x * y⁻¹)
    rwa [huc, hvc]
  obtain ⟨N, hN, ho, hf, hmem⟩ := class_inside U hopen hstab g hg
  obtain ⟨p, hp, hcp, hclass⟩ :=
    Kummer.exists_prime_of_proportion (absolute_chebotarev hM N hN ho hf g)
  exact hmem (frob p) hclass (heq p hp hcp)

/-- Pairwise agreement of the determinants at good primes yields a single
determinant function. The assertion also covers an empty family. -/
theorem common_determinant {S I : Type*} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S] {M : ℕ} (hM : M ≠ 0)
    (ρ : I → GQ →* Matrix (Fin 2) (Fin 2) S)
    (hc : ∀ i a b, Continuous (fun g => ρ i g a b))
    (heq : ∀ p : ℕ, p.Prime → p.Coprime M → ∀ i j,
      (ρ i (frob p)).det = (ρ j (frob p)).det) :
    ∃ δ : GQ → S, ∀ i g, (ρ i g).det = δ g := by
  by_cases hi : Nonempty I
  · obtain ⟨j⟩ := hi
    have hcont (i : I) : Continuous (fun g => (ρ i g).det) := by
      simp only [Matrix.det_fin_two]
      exact ((hc i 0 0).mul (hc i 1 1)).sub ((hc i 0 1).mul (hc i 1 0))
    have hclass (i : I) (g h : GQ) : (ρ i (h * g * h⁻¹)).det = (ρ i g).det := by
      rw [map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, mul_comm (ρ i h).det,
        mul_assoc, ← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one, mul_one]
    refine ⟨fun g => (ρ j g).det, ?_⟩
    intro i
    exact congrFun (continuous_class_eq_of_frob_eq (hcont i) (hcont j)
      (hclass i) (hclass j) hM (fun p hp hcp => heq p hp hcp i j))
  · exact ⟨fun _ => 1, fun i => (hi ⟨i⟩).elim⟩

open ComplexAdic

/-- Convert the complex decomposition at A times each allowed index into
the expansion used by prime transfer. Only the primes outside M are needed.
A and the level N may have arbitrary exponents at the excluded primes. -/
theorem spectrum_of_rows {H : Type*} [CommGroup H] {D : Prescription GQ H}
    {F : ℕ → B} (hf : D.frob = frob) {N A e f r : ℕ} (hA : 0 < A)
    (hAM : A ∣ D.M ^ e) (hNM : N ∣ D.M ^ f) (ι : ℂ →+* B)
    (χ : (ZMod N)ˣ →* ℂˣ) (W t : Fin r → ℕ → ℂ)
    (hW : ∀ i, IsHeckeRow χ (W i) (t i)) (hρ : ∀ i, Attached ι χ (t i))
    (hsum : ∀ n, D.allowed n → F n = ι (∑ i, W i (A * n))) :
    ∃ (s : ℕ) (E : Spectrum R (Fin s) D) (L : (Fin s → R) →ₗ[R] B),
      (∀ i a b, Continuous (fun g => E.ρ i g a b)) ∧
      (∀ n, D.allowed n → F n = L (E.a n)) := by
  choose ρ hcont hcoeff using hρ
  obtain ⟨δ, hδ⟩ := common_determinant (Nat.zero_lt_of_lt D.big).ne' ρ hcont (by
    intro p hp hcp i j
    have hpN := (hcp.pow_right f).of_dvd_right hNM
    exact Subtype.ext ((hcoeff i p hp hpN).2.trans (hcoeff j p hp hpN).2.symm))
  let E := Spectrum.ofRepresentations D ρ δ hδ
  refine ⟨r, E, fixedIndexLinear R (fun i => ι (W i A)), hcont, ?_⟩
  intro n hn
  rw [hsum n hn, map_sum, fixedIndexLinear_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine (hW i).fixed_index hA hAM hNM ι E i ?_ n hn.1
  intro p hp hcp
  rw [hf, ← E.det i]
  exact hcoeff i p hp hcp

/-- Specialization with the signature modulus itself as theta stride. -/
theorem hasExpansion_of_rows {H : Type*} [CommGroup H] {D : Prescription GQ H}
    {F : ℕ → B} (hf : D.frob = frob) {N A e f r : ℕ} (hA : 0 < A)
    (hAM : A ∣ D.M ^ e) (hNM : N ∣ D.M ^ f) (ι : ℂ →+* B)
    (χ : (ZMod N)ˣ →* ℂˣ) (W t : Fin r → ℕ → ℂ)
    (hW : ∀ i, IsHeckeRow χ (W i) (t i)) (hρ : ∀ i, Attached ι χ (t i))
    (hsum : ∀ n, D.allowed n → thetaMix D.M F n = ι (∑ i, W i (A * n))) :
    HasExpansion R D F :=
  spectrum_of_rows (F := thetaMix D.M F) hf hA hAM hNM ι χ W t hW hρ hsum

#print axioms spectrum_of_rows
#print axioms continuous_class_eq_of_frob_eq
#print axioms common_determinant
#print axioms hasExpansion_of_rows

end PrimeTwists
