module

public import PrimeTwists.Coordinates
public import PrimeTwists.GramData

@[expose] public section

/-!
# Matching the finite counting problem with literal ternary theta series

The same set of supersingular pairs persists as the norm varies.
The bijections below identify every vector on a squarefree shell, before
taking any orbit or reducing a coefficient modulo a power of two.
-/

noncomputable section
namespace PrimeTwists
open ComplexAdic OrientationCube LatticeTheta ZLattice Module
open scoped Pointwise
variable {H A : Type} [CommGroup H] [AddCommGroup A] {k a : ℕ}

structure Lattices (D : Prescription GQ H) (δ : ℤ) (m : Fin k → ℕ)
    (d : Shell D → ShellData A (U m) k) where
  I : Type
  [fin : Fintype I]
  i₀ : I
  V : I → Type
  [norm : ∀ i, NormedAddCommGroup (V i)]
  [inner : ∀ i, InnerProductSpace ℝ (V i)]
  [fd : ∀ i, FiniteDimensional ℝ (V i)]
  N : ∀ i, Submodule ℤ (V i)
  [discrete : ∀ i, DiscreteTopology (N i)]
  [full : ∀ i, IsZLattice ℝ (N i)]
  hN : ∀ i, IsEven (N i)
  charts : ∀ i, GramData (N i) (δ.natAbs * D.M)
  size : I → ℕ
  point : I → A
  pairs : ∀ n : Shell D, I ≃ (d n).S
  size_eq : ∀ n i, Fintype.card ((d n).H (pairs n i)) = size i
  point_eq : ∀ n i, (d n).P (pairs n i) = point i
  vector : ∀ (n : Shell D) i, ↥(shellIndices (hN i) (δ.natAbs*n.val)) ≃
    (d n).X (pairs n i)
  levels : ∀ i, 2 < m i
  periods : ∀ i, ∀ p : ℕ, p.Prime → p ∣ m i → p ∣ δ.natAbs * D.M
  orientation : ∀ i, Coordinates D δ.natAbs m (N i)
  labels : ∀ n i x, (orientation i).label x.val =
    (d n).coord ((d n).β (pairs n i) (vector n i x))
  choices : ∀ n, ∃ z, (d n).coord = coord m z

attribute [instance] Lattices.fin Lattices.norm Lattices.inner Lattices.fd
  Lattices.discrete Lattices.full

variable {D : Prescription GQ H} {δ : ℤ} {m : Fin k → ℕ}
  {d : Shell D → ShellData A (U m) k}

namespace Lattices
variable (L : Lattices D δ m d)

theorem h3 (i : L.I) : finrank ℝ (L.V i) = 3 := (L.charts i).rank

theorem hG (i : L.I) (p : ℕ) (hp : p.Prime) (hd : p ∣ gram (L.N i)) :
    p ∣ δ.natAbs * D.M := (L.charts i).support (L.hN i) p hp hd

theorem hsq (i : L.I) : IsSquare ((gram (L.N i) : ℚ) / gram (L.N L.i₀)) :=
  (L.charts i).square_ratio (L.charts L.i₀) (L.hN i) (L.hN L.i₀)

def c : ℕ := Finset.univ.lcm fun i => L.size i / 2

theorem common (n : Shell D) : (d n).c = L.c := by
  unfold ShellData.c Orientations.clearingFactor c
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro s _
    obtain ⟨i, rfl⟩ := (L.pairs n).surjective s
    rw [L.size_eq]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · apply Finset.lcm_dvd
    intro i _
    rw [← L.size_eq n i]
    exact Finset.dvd_lcm (Finset.mem_univ (L.pairs n i))

/-- A concrete period supported on precisely the prescribed primes. -/
def period (_ : Lattices D δ m d) : ℕ := (δ.natAbs * D.M) * ∏ i, m i

theorem base_dvd : δ.natAbs * D.M ∣ L.period :=
  dvd_mul_right _ _

theorem divides (i : Fin k) : m i ∣ L.period :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _

theorem supported (p : ℕ) (hp : p.Prime) (h : p ∣ L.period) :
    p ∣ δ.natAbs * D.M := by
  rcases hp.dvd_mul.mp h with h | h
  · exact h
  · obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff m).mp h
    exact L.periods i p hp hi

theorem period_pos (hδ : 0 < δ.natAbs) : 0 < L.period := by
  have hM := lt_trans Nat.zero_lt_one D.big
  exact Nat.mul_pos (Nat.mul_pos hδ hM)
    (Finset.prod_pos (fun i _ => lt_trans (by decide : 0 < 2) (L.levels i)))

theorem unit {u : ℤ} (hu : IsCoprime u (↑(δ.natAbs*D.M):ℤ)) :
    IsCoprime u (L.period:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime] at hu ⊢
  simp only [Int.natAbs_natCast] at hu ⊢
  apply Nat.coprime_of_dvd
  intro p hp hd hd'
  exact hp.coprime_iff_not_dvd.mp (hu.symm.of_dvd_left (L.supported p hp hd')) hd

def multiplier (π : A →+ ZMod (2^a)) (i : L.I) : R :=
  ↑(2 * L.c / L.size i) * ((π (L.point i)).val : R)

def weight (ω : ∀ i, L.N i → ℤ) (ψ : U m →* Rˣ) (i : L.I) (x : L.N i) : R :=
  (ω i x : R) * (ψ ((L.orientation i).label x) : R)

def integralSeries (ω : ∀ i, L.N i → ℤ) (π : A →+ ZMod (2^a)) (ψ : U m →* Rˣ) : ℕ → R :=
  weightedShellCoeff L.hN
    (fun i => extendWeight D δ.natAbs (L.weight ω ψ i)) (L.multiplier π)

/-- No approximation occurs in the comparison with the sum over vectors. -/
theorem coeff_eq (ω : ∀ i, L.N i → ℤ) (π : A →+ ZMod (2^a)) (ψ : U m →* Rˣ)
    (hω : ∀ n i x, ω i x.val = (d n).ω (L.pairs n i) (L.vector n i x))
    (n : Shell D) :
    L.integralSeries ω π ψ (δ.natAbs*n.val) =
      (d n).coeff π (fun u => (ψ u : R)) := by
  unfold integralSeries weightedShellCoeff ShellData.coeff
  refine Fintype.sum_equiv (L.pairs n) _ _ ?_
  intro i
  rw [shellCoeff_extendWeight (L.hN i) _ _ n.property.1, L.common, L.size_eq, nsmul_eq_mul]
  unfold multiplier shellCoeff
  rw [← Finset.sum_attach, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (L.vector n i) _ _ ?_
  intro x
  rw [weight, L.labels n i x, hω n i x, ShellData.lift, L.point_eq]
  push_cast
  ring

end Lattices
#print axioms Lattices.common
#print axioms Lattices.supported
#print axioms Lattices.coeff_eq
end PrimeTwists
