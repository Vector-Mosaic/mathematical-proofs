module

public import PrimeTwists.LatticeMatch
public import PrimeTwists.LocalWeight

@[expose] public section

/-!
# Weighted ternary series and the local input to the transfer

Construct the scalar character, impose the norm restriction by zero
extension, take all integral lifts and pass to the actual modular form.
Only on squarefree shells is an identification with orbit weights needed.
-/

noncomputable section
namespace PrimeTwists

open ComplexAdic OrientationCube LatticeTheta ZLattice Module
open scoped Pointwise

variable {H A : Type} [CommGroup H] [AddCommGroup A] {k a : ℕ}
  {D : Prescription GQ H} {δ : ℤ} {m : Fin k → ℕ}
  {d : Shell D → ShellData A (U m) k}

namespace Lattices
variable (L : Lattices D δ m d) (S : ∀ i, SignData D δ (L.N i))
  (hδ : δ ≡ 1 [ZMOD 4]) (hs : Squarefree δ.natAbs)

theorem delta_dvd : δ.natAbs ∣ L.period :=
  (dvd_mul_right _ _).trans L.base_dvd

def character (hδ : δ ≡ 1 [ZMOD 4]) (ψ : U m →* Rˣ) : DirichletCharacter ℂ L.period :=
  genusCharAt hδ L.delta_dvd * Coordinates.dirichlet L.divides ψ

include hs in
theorem periodic (ψ : U m →* Rˣ) (i : L.I) :
    Periodic ((L.period:ℝ) • L.N i)
      (fun x => fromIntegral (extendWeight D δ.natAbs
        (L.weight (fun j => (S j).sign) ψ i) x)) := by
  apply periodic_extendWeight_map fromIntegral (L.hN i)
    (Nat.pos_of_ne_zero hs.ne_zero) L.base_dvd
  intro x y hx hy hxy
  dsimp only [weight]
  rw [(S i).periodic L.delta_dvd x y hx hy hxy,
    (L.orientation i).periodic L.divides x y hx hy hxy]

include hs in
theorem scalar (ψ : U m →* Rˣ) (i : L.I) (u : ℤ)
    (hu : IsCoprime u (↑(δ.natAbs * D.M) : ℤ)) (x : L.N i) :
    fromIntegral (extendWeight D δ.natAbs (L.weight (fun j => (S j).sign) ψ i) (u • x)) =
      L.character hδ ψ u *
        fromIntegral (extendWeight D δ.natAbs (L.weight (fun j => (S j).sign) ψ i) x) := by
  refine extendWeight_scalar_map fromIntegral (L.hN i) (Nat.pos_of_ne_zero hs.ne_zero)
    (L.character hδ ψ) ?_ u hu x
  intro d hd y hy
  have hd' := L.unit hd
  dsimp only [weight, character]
  rw [(S i).smul (L.hN i) hδ hs d hd y hy, Int.cast_mul, map_mul, map_mul,
    (L.orientation i).scalar (L.hN i) (Nat.pos_of_ne_zero hs.ne_zero) L.divides ψ d hd hd' y hy,
    MulChar.mul_apply, genusCharAt_apply hδ L.delta_dvd hd', map_mul, map_intCast]
  ring

include hδ hs in
theorem ternary (π : A →+ ZMod (2^a)) (ψ : U m →* Rˣ) :
    IsTernary D δ.natAbs (L.integralSeries (fun i => (S i).sign) π ψ) := by
  have : NeZero L.period := ⟨(L.period_pos (Nat.pos_of_ne_zero hs.ne_zero)).ne'⟩
  exact IsTernary.ofFamily L.hN L.h3 L.supported L.hG L.i₀ L.hsq (L.character hδ ψ)
    _ _ (L.periodic S hs ψ) (L.scalar S hδ hs ψ)

include hδ hs in
/-- This theorem consumes actual lattice and torsion-plane data. In
particular no modularity, congruence, prime-index or coefficient-size
hypothesis occurs in the inputs specific to the ternary series. -/
theorem realizes (hn : NewformInput embedding) (hf : D.frob = frob)
    (hbM : δ.natAbs ∣ D.M) (h2 : 2 ∣ D.M)
    (hω : ∀ n i x, (S i).sign x.val = (d n).ω (L.pairs n i) (L.vector n i x))
    (π : A →+ ZMod (2^a)) (n₀ : Shell D) (β₀ : Labels k) :
    Realizes n₀ β₀ (fun n β => π ((d n).value β)) := by
  have : Finite (U m) := OrientationCube.finite m L.levels
  apply realizes_of_ternary hn hf (Nat.pos_of_ne_zero hs.ne_zero) hbM h2 d π n₀ β₀
    (fun n => (L.common n).trans (L.common n₀).symm)
    (flip m) (involutions m) (independent m L.levels)
  · obtain ⟨z, hz⟩ := L.choices n₀
    rw [hz]
    exact seed_orbit m z β₀
  · intro ψ
    exact ⟨_, L.ternary S hδ hs π ψ, L.coeff_eq _ π ψ hω⟩

end Lattices
#print axioms Lattices.periodic
#print axioms Lattices.scalar
#print axioms Lattices.ternary
#print axioms Lattices.realizes
end PrimeTwists
