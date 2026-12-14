module

public import PrimeTwists.OrientedCM

@[expose] public section

/-!
# Geometric input in terms of unordered embeddings

This formulation no longer asks for a family of coefficient identities,
orientations, labelled orbits, or theta data. The supplied isogenies
concern just one tangent. The order model and the exceptional primes
are independent of any signature modulus or choice of Fourier characters.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve OrderTate
open CMWindow OrientationCube

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
  {n : ℕ} {δ d : ℤ} {M : ReductionModel n δ s} {C : CMCollection}

/-- One instance of the geometric hypotheses at a single maximal order.
The equality in the last field allows the original class presentation
to be retained when the same discriminant is encountered again. -/
structure LiftAt (C : CMCollection) (Y₀ : ClassPoint B δ d) (M : ReductionModel n δ s)
    (m : ℕ) (e : ℤ) (F : Fundamental δ m) (U : Unordered M m) : Prop where
  all_levels : ∀ l, Level.Satisfies n (c δ m) l →
    ∃ Y : ClassPoint B δ e, C B δ e Y ∧ Nonempty (U.AtLevel F l Y)
  initial : e = d → ∃ l, Nonempty (U.AtLevel F l Y₀)

/-- Given the order model, only the individual odd fundamental
discriminants with split level and inert reduction are involved in
the correspondence. No comparison across indices is required. -/
def HasLifting (C : CMCollection) (Y₀ : ClassPoint B δ d)
    (M : ReductionModel n δ s) : Prop :=
  ∀ (m : ℕ) (e : ℤ), e.natAbs = m → HeegnerPair n δ e →
    legendreSym p (disc δ m) = -1 → ∀ F : Fundamental δ m,
    ∃ U : Unordered M m, LiftAt C Y₀ M m e F U

/-- Geometric input. The place can be any good extension above a prime
away from the level and finitely many exceptions. The order model
does not depend on the future prescription. -/
structure ReductionInput (N : ShortCurve → ℕ) (C : CMCollection) : Prop where
  seed : ∀ (B : ShortCurve) (δ d : ℤ), HeegnerPair (N B) δ d →
    ∃ Y : ClassPoint B δ d, C B δ d Y
  lift : ∀ (B : ShortCurve) (δ d : ℤ), HeegnerPair (N B) δ d →
    ∀ Y : ClassPoint B δ d, C B δ d Y →
    ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime (N B) → 3 < p →
      ∃ M : ReductionModel (N B) δ s, HasLifting C Y M

namespace HasLifting
variable {Y₀ : ClassPoint B δ d}
  {ε : ℤˣ} {H : Type} [CommGroup H] {D : Prescription GQ H}
  (h : HasLifting C Y₀ M) (W : CMWindow n δ ε p D) (b : TangentBasis p s.field)

include h in
theorem at_shell (m : Shell D) :
    ∃ U : Unordered M m.val, LiftAt C Y₀ M m.val ((ε : ℤ) * m.val) (W.fund m) U := by
  apply h _ _ _ (W.pair m) (W.inert m.val m.property.1)
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

include h in
theorem oriented (m : Shell D) (β : Labels (Level.width n)) :
    ∃ Y : ClassPoint B δ ((ε : ℤ) * m.val), C B δ _ Y ∧
      Nonempty (OrientedCM s (M.shell W b m) β Y) := by
  obtain ⟨U,hU⟩ := h.at_shell W m
  obtain ⟨Y,hY,⟨A⟩⟩ := hU.all_levels _ (U.satisfies W b m β)
  exact ⟨Y,hY,⟨A.oriented W b m U β⟩⟩

include h in
theorem at_seed (m : Shell D) (he : (ε : ℤ) * m.val = d) :
    ∃ β : Labels (Level.width n), Nonempty (OrientedCM s (M.shell W b m) β Y₀) := by
  obtain ⟨U,hU⟩ := h.at_shell W m
  obtain ⟨l,⟨A⟩⟩ := hU.initial he
  obtain ⟨β,_,ht⟩ := U.seed_label W b m (A.classes A.base).val
  have he' := ht.trans (A.classes A.base).property
  have A' : U.AtLevel (W.fund m) (U.target W b m β) Y₀ := he'.symm ▸ A
  exact ⟨β,⟨A'.oriented W b m U β⟩⟩

include h in
theorem choose_points (n₀ : Shell D) (he : (ε : ℤ) * n₀.val = d)
    (hY : C B δ d Y₀) :
    ∃ Y : ∀ m : Shell D, Labels (Level.width n) → ClassPoint B δ ((ε : ℤ) * m.val),
      (∀ m β, C B δ _ (Y m β)) ∧
      (∀ m β, Nonempty (OrientedCM s (M.shell W b m) β (Y m β))) ∧
      ∃ β₀, (Y n₀ β₀).point = Y₀.point := by
  subst d
  obtain ⟨β₀,hs⟩ := h.at_seed W b n₀ rfl
  have aux (m : Shell D) (β : Labels (Level.width n)) :
      ∃ Y : ClassPoint B δ ((ε : ℤ) * m.val), C B δ _ Y ∧
        Nonempty (OrientedCM s (M.shell W b m) β Y) ∧
        (m = n₀ ∧ β = β₀ → Y.point = Y₀.point) := by
    by_cases hsame : m = n₀ ∧ β = β₀
    · rcases hsame with ⟨rfl,rfl⟩
      exact ⟨Y₀,hY,hs,fun _ => rfl⟩
    · obtain ⟨Y,hc,hb⟩ := h.oriented W b m β
      exact ⟨Y,hc,hb,fun he => False.elim (hsame he)⟩
  choose Y hC hcm h₀ using aux
  exact ⟨Y,hC,hcm,β₀,h₀ _ _ ⟨rfl,rfl⟩⟩

end HasLifting

#print axioms HasLifting.at_seed
#print axioms HasLifting.choose_points
end PrimeTwists
