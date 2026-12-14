module

public import PrimeTwists.Trace
public import PrimeTwists.Hecke
public import PrimeTwists.FixedIndex
public import PrimeTwists.Filtration
public import PrimeTwists.Clopen

@[expose] public section

/-!
# Quadratic signatures and the Hecke expansion

The integer M is a modulus for the local data. All indices used by the
recurrence are prime to M. The fixed Fourier index A in the paper is
absorbed into the linear functional. The group G is intended to be a
Galois group and H the finite group of quadratic signatures.
-/

namespace PrimeTwists

/-- The Frobenius representatives are arbitrary away from good primes. -/
structure Prescription (G H : Type*) [Group G] [CommGroup H] [TopologicalSpace G] where
  M : ℕ
  big : 1 < M
  sig : ℕ → H
  mod_sig : ∀ n, sig (n % M) = sig n
  sig_one : sig 1 = 1
  sig_mul : ∀ p n, Nat.Coprime (p*n) M → sig (p*n) = sig p * sig n
  χ : G →* H
  self_inv : ∀ g, (χ g)⁻¹ = χ g
  open_fibres : ∀ s, IsOpen {g | χ g = s}
  frob : ℕ → G
  good : ∀ p, Nat.Prime p → Nat.Coprime p M → χ (frob p) = sig p
  s : H
  nontrivial : s ≠ 1

namespace Prescription

variable {G H : Type*} [Group G] [CommGroup H] [TopologicalSpace G]
variable (D : Prescription G H)

/-- This includes nonsquarefree integers. -/
def allowed (n : ℕ) : Prop := Nat.Coprime n D.M ∧ D.sig n = D.s

theorem zero_bad : ¬Nat.Coprime 0 D.M := by
  simpa using D.big.ne'

theorem pos (n : ℕ) (h : D.allowed n) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact D.zero_bad h.1)

theorem residue (n m : ℕ) (hn : D.allowed n) (_hm : 0 < m)
    (heq : m % D.M = n % D.M) : D.allowed m := by
  refine ⟨?_, ?_⟩
  · have hc := hn.1
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hc ⊢
    rw [heq]
    exact hc
  · rw [← D.mod_sig m, heq, D.mod_sig, hn.2]

/-- The input from arithmetic Chebotarev. It is stated for arbitrary open
normal subgroups of finite index with no mention of the Fourier coefficients. -/
def Chebotarev : Prop :=
  ∀ (N : Subgroup G), N.Normal → IsOpen (N : Set G) → N.FiniteIndex →
    ∀ g : G, PrimeProportion fun p => Nat.Coprime p D.M ∧
      ∃ h : G, (h * g * h⁻¹)⁻¹ * D.frob p ∈ N

end Prescription

/-- Simultaneous unramified Hecke eigenvalues and their 2-dimensional
representations. No semisimplicity assertion at bad primes is needed. -/
structure Spectrum (R ι : Type*) {G H : Type*} [CommRing R] [Group G]
    [CommGroup H] [TopologicalSpace G] (D : Prescription G H) where
  ρ : ι → G →* Matrix (Fin 2) (Fin 2) R
  δ : G → R
  det : ∀ i g, (ρ i g).det = δ g
  a : ℕ → ι → R
  unit : a 1 = 1
  mul : ∀ m n, Nat.Coprime m n → Nat.Coprime (m*n) D.M → a (m*n) = a m * a n
  prime : ∀ p, Nat.Prime p → Nat.Coprime p D.M → a p = fun i => (ρ i (D.frob p)).trace
  power : ∀ p e, Nat.Prime p → Nat.Coprime (p^(e+2)) D.M →
    a (p^(e+2)) = (fun i => (ρ i (D.frob p)).trace) * a (p^(e+1)) -
      δ (D.frob p) • a (p^e)

namespace Spectrum

variable {R G H ι B : Type*} [CommRing R] [Group G] [CommGroup H] [TopologicalSpace G]
variable {D : Prescription G H} (E : Spectrum R ι D)

def traces (g : G) (i : ι) : R := (E.ρ i g).trace

theorem class_function (g h : G) : E.traces (h*g*h⁻¹) = E.traces g := by
  ext i
  unfold traces
  rw [map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

/-- In particular the span is over the ring R, even if the functional
subsequently applied to it is defined using denominators. -/
theorem span {n : ℕ} (hn : D.allowed n) :
    E.a n ∈ Submodule.span R (E.traces '' {g | D.χ g = D.s}) := by
  have hd : ∀ n m : ℕ, Nat.Coprime n D.M → m ∣ n → Nat.Coprime m D.M :=
    fun _ _ hc h => hc.of_dvd_left h
  have hrec := hecke_recurrence_of_prime_powers (fun n => Nat.Coprime n D.M)
    hd D.zero_bad E.a (fun p => E.traces (D.frob p)) (fun p => E.δ (D.frob p))
    E.mul E.prime E.power
  have hs : ∀ p n, Nat.Prime p → Nat.Coprime (p*n) D.M →
      D.sig (p*n) = D.χ (D.frob p) * D.sig n := by
    intro p m hp hc
    rw [D.good p hp (hd _ _ hc (dvd_mul_right p m)), D.sig_mul p m hc]
  have hne : D.sig n ≠ 1 := by rw [hn.2]; exact D.nontrivial
  have h := hecke_span E.traces E.δ (trace_mul E.ρ E.δ E.det)
    D.χ D.self_inv (fun m => Nat.Coprime m D.M) hd D.sig D.sig_one D.frob hs
    E.a E.unit hrec hn.1 (D.pos n hn) hne
  rwa [hn.2] at h

variable [AddCommGroup B] [Module R B]

/-- A nonvanishing linear combination modulo a submodule gives a single
nonvanishing trace in the prescribed signature. -/
theorem trace_witness (L : (ι → R) →ₗ[R] B) (J : Submodule R B) {n : ℕ}
    (hn : D.allowed n) (hout : L (E.a n) ∉ J) :
    ∃ g, D.χ g = D.s ∧ L (E.traces g) ∉ J := by
  by_contra! h
  apply hout
  change E.a n ∈ J.comap L
  refine (Submodule.span_le.mpr ?_) (E.span hn)
  rintro _ ⟨g, hg, rfl⟩
  exact h g hg

end Spectrum

#print axioms Spectrum.class_function
#print axioms Spectrum.span
#print axioms Spectrum.trace_witness
end PrimeTwists
