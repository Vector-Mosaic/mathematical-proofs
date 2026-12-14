module

public import PrimeTwists.Spectrum
public import PrimeTwists.Rows

@[expose] public section

/-!
# Integral Hecke tuples from a family of representations

Define the normalized coefficients by prime-power recurrence and coprime
multiplicativity in the coefficient ring. The complex eigenrows themselves
need no normalization. At a fixed positive index A the scale of each row is
its coefficient at A, which can even be zero.
-/

namespace PrimeTwists

variable {R G H I : Type*} [CommRing R] [Group G] [CommGroup H] [TopologicalSpace G]

namespace Spectrum

/-- The coefficient of the e-th power of a prime with trace vector u and
common determinant d. -/
def localCoeff (u : I → R) (d : R) : ℕ → I → R
  | 0 => 1
  | 1 => u
  | e + 2 => u * localCoeff u d (e + 1) - d • localCoeff u d e

/-- Multiply the local coefficients at the distinct prime divisors. -/
def normalized (u : ℕ → I → R) (d : ℕ → R) (n : ℕ) : I → R :=
  n.factorization.prod (fun p => localCoeff (u p) (d p))

theorem normalized_pow (u : ℕ → I → R) (d : ℕ → R) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    normalized u d (p ^ e) = localCoeff (u p) (d p) e := by
  rw [normalized, hp.factorization_pow, Finsupp.prod_single_index (by rfl)]

/-- Build all the normalized coefficients over R directly from integral
representations, with no hypothesis on the denominators of a linear functional. -/
def ofRepresentations (D : Prescription G H) (ρ : I → G →* Matrix (Fin 2) (Fin 2) R)
    (δ : G → R) (hδ : ∀ i g, (ρ i g).det = δ g) : Spectrum R I D where
  ρ := ρ
  δ := δ
  det := hδ
  a := normalized (fun p i => (ρ i (D.frob p)).trace) (fun p => δ (D.frob p))
  unit := by simp [normalized]
  mul m n hc _ := by
    simp only [normalized, Nat.factorization_mul_of_coprime hc]
    exact Finsupp.prod_add_index_of_disjoint hc.disjoint_primeFactors _
  prime p hp _ := by
    rw [normalized, hp.factorization, Finsupp.prod_single_index (by rfl)]
    rfl
  power p e hp _ := by
    rw [normalized_pow _ _ hp, normalized_pow _ _ hp, normalized_pow _ _ hp]
    rfl

end Spectrum

variable {D : Prescription G H} {B : Type*} [Field B] [Algebra R B]

/-- Away from the prescribed primes, the projected row equals its value at A
times the normalized coefficient. Prime factors common to A and N are allowed.
No division by the row value or by a prime eigenvalue is used. -/
theorem IsHeckeRow.fixed_index {N A e f : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}
    {W t : ℕ → ℂ} (ht : IsHeckeRow χ W t)
    (hA : 0 < A) (hAM : A ∣ D.M ^ e) (hNM : N ∣ D.M ^ f)
    (ι : ℂ →+* B) (E : Spectrum R I D) (i : I)
    (hpr : ∀ p : ℕ, p.Prime → ∀ h : p.Coprime N,
      algebraMap R B ((E.ρ i (D.frob p)).trace) = ι (t p) ∧
      algebraMap R B (E.δ (D.frob p)) = ι (p * (χ (ZMod.unitOfCoprime p h) : ℂ)))
    (n : ℕ) (hc : n.Coprime D.M) :
    ι (W (A * n)) = ι (W A) * algebraMap R B (E.a n i) := by
  have hrec := hecke_recurrence_of_prime_powers (fun n => Nat.Coprime n D.M)
    (fun _ _ h hd => h.of_dvd_left hd) D.zero_bad E.a
    (fun p j => (E.ρ j (D.frob p)).trace) (fun p => E.δ (D.frob p))
    E.mul E.prime E.power
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · simp [h1, E.unit]
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm := hc.of_dvd_left (dvd_mul_left m p)
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact D.zero_bad hm)
    have hmlt : m < p * m := lt_mul_of_one_lt_left hmpos hp.one_lt
    have hcp := hc.of_dvd_left (dvd_mul_right p m)
    have hpN := (hcp.pow_right f).of_dvd_right hNM
    have hpA := (hcp.pow_right e).of_dvd_right hAM
    obtain ⟨htr, hdet⟩ := hpr p hp hpN
    have hmain := ih m hmlt hm
    rw [mul_left_comm A p m, ht p hp hpN _ (Nat.mul_pos hA hmpos).ne', hrec p m hp hc]
    by_cases hpm : p ∣ m
    · -- The second occurrence of p comes from m, since p is prime to A.
      have hsub := ih (m / p) ((Nat.div_le_self _ _).trans_lt hmlt)
        (hm.of_dvd_left (Nat.div_dvd_of_dvd hpm))
      rw [map_mul] at hdet
      simp only [ite_eq_left hpm, ite_eq_left (dvd_mul_of_dvd_right hpm A), Nat.mul_div_assoc _ hpm,
        Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
        htr, hdet, hmain, hsub]
      ring
    · have hpa : ¬ p ∣ A * m := fun hd =>
        hpm ((hp.dvd_mul.mp hd).resolve_left (hp.coprime_iff_not_dvd.mp hpA))
      simp only [ite_eq_right hpm, ite_eq_right hpa, sub_zero, Pi.mul_apply, map_mul, htr, hmain]
      ring

#print axioms Spectrum.ofRepresentations
#print axioms IsHeckeRow.fixed_index

end PrimeTwists
