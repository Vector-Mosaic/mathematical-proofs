module

public import PrimeTwists.ClassPoint
public import PrimeTwists.LocalWeightInput
public import PrimeTwists.SignAssembly

@[expose] public section

/-!
# From a CM lifting correspondence and local lattices to prime-index points

There is no assumption on theta coefficients, occurrence of primes,
or on the orders of any of the points in the input data. The auxiliary
reduction for the torsion cutoff need not be part of those data.
-/

noncomputable section
namespace PrimeTwists
set_option maxHeartbeats 900000
open ComplexAdic LatticeTheta ZLattice OrientationCube
open scoped Classical WeierstrassCurve

variable {H : Type} [CommGroup H] {δ : ℤ} {k p q : ℕ}
  {B : ShortCurve} [Fact p.Prime] [Fact q.Prime]

theorem shell_useful {D : Prescription GQ H} {b : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {N : Submodule ℤ V}
    [DiscreteTopology N] [IsZLattice ℝ N] (hN : IsEven N) (n : Shell D)
    (x : ↥(shellIndices hN (b*n.val))) : useful D b x.val := by
  refine ⟨n.val,n.property.1,?_⟩
  have hx : x.val ∈ (shellIndex : N → ℕ) ⁻¹' {b*n.val} := by
    rw [shellIndex_fiber hN]
    exact x.property
  exact hx

/-- The equalities with the lattice have content before any counting,
at the level of individual vectors and local pairing planes. -/
structure Geometry (D : Prescription GQ H) (δ : ℤ) (d : Shell D → ℤ)
    (s : Fibre B p) (k : ℕ) (hs : Squarefree δ.natAbs) (hM : δ.natAbs ∣ D.M) where
  m : Fin k → ℕ
  W : Shell D → ShellData.TorsionShell s.small (U m) k
  index : ∀ n, (W n).J ≃ ↥δ.natAbs.primeFactors
  hr : ∀ n j, (W n).r j = (index n j).val
  L : Lattices D δ m (fun n => (W n).data)
  S : ∀ i, SignInput D δ (L.N i)
  compatible : ∀ (n : Shell D) (i : L.I) (x : ↥(shellIndices (L.hN i) (δ.natAbs*n.val))) j j', (S i).index j = index n j' →
    SignData.Isometric
      (((S i).data hs hM).torsion x.val (shell_useful (b:=δ.natAbs) (L.hN i) n x) j)
      ((W n).T (L.pairs n i) (L.vector n i x) j')
  Y : ∀ n, Labels k → ClassPoint B δ (d n)
  cm : ∀ n β, OrientedCM s (W n) β (Y n β)

namespace Geometry
variable {D : Prescription GQ H} {d : Shell D → ℤ} {s : Fibre B p}
    {hs : Squarefree δ.natAbs} {hM : δ.natAbs ∣ D.M}
    (Z : Geometry D δ d s k hs hM)
    (hδ : δ ≡ 1 [ZMOD 4]) (t : Fibre B q)

theorem signs (n : Shell D) (i : Z.L.I) (x : ↥(shellIndices (Z.L.hN i) (δ.natAbs*n.val))) :
    ((Z.S i).data hs hM).sign x.val =
      (Z.W n).data.ω (Z.L.pairs n i) (Z.L.vector n i x) :=
  ((Z.S i).data hs hM).agrees_shell x.val (shell_useful (b:=δ.natAbs) (Z.L.hN i) n x) (Z.W n)
    (Z.index n) (Z.hr n) (Z.L.pairs n i) (Z.L.vector n i x) (Z.compatible n i x)

def reductions (n : Shell D) (β : Labels k) : Reductions s.small t.small :=
  (Z.cm n β).reductions hδ hs (Z.index n) (Z.hr n) t

include hδ in
theorem prime_points (hn : NewformInput embedding) (hf : D.frob = frob)
    (h2 : 2 ∣ D.M) (n₀ : Shell D) (β₀ : Labels k)
    (large : (Nat.card t.small).factorization 2 + k + 1 <
      (addOrderOf (s.red (Z.Y n₀ β₀).point)).factorization 2) :
    ChebotarevClass fun r => ∃ h : D.allowed r ∧ Squarefree r, ∃ β, addOrderOf (Z.Y ⟨r,h⟩ β).point = 0 := by
  have h := nontorsion_class (Z.reductions hδ t) n₀ β₀
    (by rwa [show addOrderOf ((Z.reductions hδ t n₀ β₀).reduce
      (Z.reductions hδ t n₀ β₀).point) = _ from
      (Z.cm n₀ β₀).order hδ hs (Z.index n₀) (Z.hr n₀) t])
    (fun _ π => Z.L.realizes (fun i => (Z.S i).data hs hM) hδ hs hn hf hM h2 Z.signs π n₀ β₀)
  rw [hf] at h
  apply h.arithmetic.mono
  rintro r _ ⟨hr,β,hβ⟩
  exact ⟨hr, β, ((Z.cm ⟨r,hr⟩ β).infinite hδ hs (Z.index _) (Z.hr _) t).mp hβ⟩

end Geometry

#print axioms Geometry.signs
#print axioms Geometry.prime_points
end PrimeTwists
