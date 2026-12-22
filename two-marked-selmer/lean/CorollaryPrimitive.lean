import Corollary

/-!
# Example of an infinite family of tests

Exclude a simultaneous common factor of weights (1,3,2,2). The local
test fits modulo p³ and the discriminant scales with weight twelve.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary
open Coverage Exhaust

def Common (p : ℕ) (x : Label) : Prop :=
  (p:ℤ) ∣ x.1 ∧ (p:ℤ)^3 ∣ x.2.1 ∧ (p:ℤ)^2 ∣ x.2.2.1 ∧ (p:ℤ)^2 ∣ x.2.2.2

def primitive : Set Label := {x | ∀ p : ℕ, p.Prime → ¬Common p x}

def primitiveTest : Tests where
  exponent _ := 3
  accepted p := if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    univ.filter (fun u : Quad (p^3) =>
      ¬ ((project p u).1 = 0 ∧ u.2.1 = 0 ∧
        (project (p^2) u).2.2.1 = 0 ∧ (project (p^2) u).2.2.2 = 0))
  else ∅

theorem primitive_allows {p : ℕ} (hp : p.Prime) (x : Label) :
    primitiveTest.allows p x ↔ ¬Common p x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : project p (red (p^3) x) = red p x :=
    project_int (dvd_pow (dvd_refl p) (by decide : 3 ≠ 0)) _ _ _ _
  have h2 : project (p^2) (red (p^3) x) = red (p^2) x :=
    project_int (pow_dvd_pow p (by decide : 2 ≤ 3)) _ _ _ _
  rw [Tests.allows,primitiveTest]
  simp only [dite_eq_left hp,mem_filter,mem_univ,true_and,h1,h2]
  simp only [red,Frequency.residue,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Common]

theorem primitive_discriminant (p a b r s : ℤ) :
    (model (p*a,p^3*b,p^2*r,p^2*s)).Δ = p^12 * (model (a,b,r,s)).Δ := by
  simp only [model,third,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem common_square {p : ℕ} {x : Label} (h : Common p x) : Ordinary.Square p x := by
  rcases x with ⟨a,b,r,s⟩
  change (p:ℤ) ∣ a ∧ (p:ℤ)^3 ∣ b ∧ (p:ℤ)^2 ∣ r ∧ (p:ℤ)^2 ∣ s at h
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨r,rfl⟩,⟨s,rfl⟩⟩ := h
  rw [Ordinary.Square, ← Int.natCast_dvd, Nat.cast_pow, primitive_discriminant]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2 ≤ 12)) _

theorem primitive_large : primitiveTest.Large := by
  constructor
  · intro p hp
    have hn : primitiveTest.allows p (1,0,0,0) := by
      rw [primitive_allows hp]
      exact fun h => hp.not_dvd_one (Int.natCast_dvd.mp h.1)
    have hc : 0 < (primitiveTest.accepted p).card := card_pos.mpr ⟨_,hn⟩
    have := hp.pos
    unfold density
    positivity
  · exact ⟨0,fun _ hp _ _ hx =>
      (primitive_allows hp _).mpr (fun h => hx (common_square h))⟩

theorem primitive_mean (h : ExactAverage) (ht : Tight) :
    Tendsto (fun N => (∑ x ∈ below primitive N, (Nat.card (Selmer.Sel₂ x):ℝ)) /
      (below primitive N).card) atTop (𝓝 12) := by
  have he : primitive = primitiveTest.family := by
    ext x
    exact forall_congr' fun _ => forall_congr' fun hp => (primitive_allows hp x).symm
  rw [he]
  exact large_mean h ht primitiveTest primitive_large

end TwoMarked.Corollary
