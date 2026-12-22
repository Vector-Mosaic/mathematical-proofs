import ProjectionRecovery
import ProjectionImage
import PackingNode
import TransferenceBridge

/-!
# Counting strict pairs over one projected form

The selector chooses one of four ordered index pairs. For each fixed
choice the determinant projection identifies the retained short point,
the short coefficients, and at most one rational orbit per label.
Thus the full contribution above a form costs at most one cap count.
-/

noncomputable section
namespace TwoMarked.Projection
open Orbit Exhaust Moving Finset
open scoped Classical

variable {m N p : ℕ} {u : Coverage.Quad m} {M : ℚ} {C τ : ℝ}
    {E : Finset StrictPair} {B : StrictPair → Mat ℤ}

def InjectiveOn (E : Finset StrictPair) (B : StrictPair → Mat ℤ) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 →
    (∃ g : G ℚ, g • rational (B a) = rational (B b)) → a = b

def Represented (u : Coverage.Quad m) (N : ℕ) (M : ℚ) (C τ : ℝ)
    (a : StrictPair) (A : Mat ℤ) : Prop :=
  a.1 ∈ unitFamily u N ∧ label (rational A) = scaled M a.1 ∧
    ∀ i j, |(A i j:ℝ)| ≤ radius C τ N

def rangePrime (N p : ℕ) : Prop := p.Prime ∧ N^1499 < p^12000 ∧ p^50 ≤ N^9

def eligible (N p : ℕ) (a : StrictPair) (A : Mat ℤ) : Prop :=
  Moving.square N a.1 p ∧ ¬p ∣ (model a.1).c₄.natAbs ∧
    ∃ ℓ : Flags.Flag p, Flags.Balanced ℓ ∧ pack A ∈ Flags.L ℓ

def Admissible (u : Coverage.Quad m) (N : ℕ) (M : ℚ) (C τ : ℝ)
    (a : StrictPair) (A : Mat ℤ) : Prop :=
  Represented u N M C τ a A ∧ ∃ p, rangePrime N p ∧ eligible N p a A

theorem not_repeated (hu : Witnessed u) {x : Label} (hx : x ∈ unitFamily u N) :
    ¬UpperBound.Repeated x := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  exact Witness.noRepeated hq (h _ _ hx).1

theorem below_all {x : Label} (hx : x ∈ unitFamily u N) : x ∈ below Set.univ N :=
  mem_below.mpr ⟨Set.mem_univ _, (mem_below.mp hx).2⟩

def nodeCost (K ε : ℝ) (N p : ℕ) :=
  K * (Nat.nthRoot 12 N:ℝ)^ε * ((Nat.nthRoot 12 N:ℝ)^12/(p:ℝ)^2)^(0.0551:ℝ)

def CapBound (K ε : ℝ) : Prop :=
  ∀ (N p : ℕ) (x : Label), x ∈ below Set.univ N → ¬ UpperBound.Reducible x →
    p.Prime → 3 < p → ¬ p ∣ (model x).c₄.natAbs → p^2 ∣ (model x).Δ.natAbs →
    ∀ (i : Fin 2) (j : Fin 3) (S : Finset Label),
    Packing.Fibre N x i j S → (S.card:ℝ) ≤ nodeCost K ε N p

theorem cap_bound {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ CapBound K ε :=
  Packing.selected_fibre_bound hε

def above (B : StrictPair → Mat ℤ) (i : Fin 2) (j : Fin 3)
    (f : Bidegree.Form) (a : StrictPair) := form i (B a) = f ∧ Packing.Selected a.1 i j

theorem fibre_bound (hu : Witnessed u) (hM : M ≠ 0)
    (hB : InjectiveOn E B)
    (hE : ∀ a ∈ E, Represented u N M C τ a (B a) ∧ eligible N p a (B a))
    {K ε : ℝ} (hK : 0 < K) (hcap : CapBound K ε)
    (hp : 3 < p) (i : Fin 2) (j : Fin 3) (f : Bidegree.Form)
    (hf : ∀ a ∈ E, above B i j f a) : (E.card:ℝ) ≤ nodeCost K ε N p := by
  by_cases he : E.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    unfold nodeCost
    positivity
  have hi : Set.InjOn (fun a : StrictPair => a.1) (↑E) := by
    intro a ha b hb heq
    have hx := (hE a ha).1.1
    apply hB a ha b hb heq
    refine recover_rational i hM (mem_below.mp hx).2.2 (not_repeated hu hx) (hE a ha).1.2.1 ?_ ?_
    · exact ((hE b hb).1.2.1.trans (congrArg (scaled M) heq.symm))
    · exact rational_form i ((hf a ha).1.trans (hf b hb).1.symm)
  obtain ⟨b,hb⟩ := he
  obtain ⟨⟨hy,hc,_⟩,⟨hp₀,_,hΔ⟩,hc₄,_⟩ := hE b hb
  rw [← card_image_of_injOn hi]
  apply hcap N p b.1 (below_all hy) (Exhaust.irreducible hu hy) hp₀ hp hc₄ hΔ i j
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨hx,ha',_⟩ := (hE a ha).1
  have hm := recover_mark i hM (mem_below.mp hx).2.2 (not_repeated hu hx)
    (mem_below.mp hy).2.2 (not_repeated hu hy) ha' hc
    (rational_form i ((hf a ha).1.trans (hf b hb).1.symm))
  exact ⟨below_all hx,hm.1,hm.2,(hf a ha).2⟩

theorem cover_bound {α β : Type*} (E : Finset α) (T : Finset β) (r : α → β → Prop)
    (w : β → ℝ)
    (h : ∀ a ∈ E, ∃ b ∈ T, r a b)
    (hc : ∀ b ∈ T, ∀ F : Finset α, (∀ a ∈ F, a ∈ E ∧ r a b) → (F.card:ℝ) ≤ w b) :
    (E.card:ℝ) ≤ ∑ b ∈ T, w b := by
  let F := fun b => E.filter fun a => r a b
  have hs : E ⊆ T.biUnion F := by
    intro a ha
    obtain ⟨b,hb,hab⟩ := h a ha
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ha,hab⟩⟩
  have hh := (card_le_card hs).trans card_biUnion_le
  apply (Nat.cast_le (α := ℝ) |>.mpr hh).trans
  rw [Nat.cast_sum]
  exact sum_le_sum fun b hb => hc b hb (F b) fun a ha => mem_filter.mp ha

def pairs : Finset (Fin 2 × Fin 3) := univ.filter fun k => k.1.castSucc ≠ k.2

theorem card_pairs : pairs.card = 4 := by
  unfold pairs
  decide

theorem InjectiveOn.mono {F : Finset StrictPair} (h : InjectiveOn E B) (hs : F ⊆ E) :
    InjectiveOn F B :=
  fun a ha b hb => h a (hs ha) b (hs hb)

/-- One prime, with all four projections and all balanced flags included. -/
theorem prime_bound (hu : Witnessed u) (hM : M ≠ 0)
    (hB : InjectiveOn E B)
    (hE : ∀ a ∈ E, Represented u N M C τ a (B a) ∧ eligible N p a (B a))
    {K ε : ℝ} (hK : 0 < K) (hcap : CapBound K ε)
    {D : ℕ} (hD : DualEstimate D) (hp : p.Prime) (h₃ : 3 < p) :
    (E.card:ℝ) ≤ 4 * (cost D *
      ((8*(radius C τ N)^2)^9 / (p:ℝ)^2 + (p:ℝ)^(2.5:ℝ))) * nodeCost K ε N p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let T := pairs ×ˢ possible p (radius C τ N)
  have hsub (a : StrictPair) (ha : a ∈ E) :
      ∃ s ∈ T, above B s.1.1 s.1.2 s.2 a := by
    obtain ⟨⟨hx,_,hb⟩,_,_,ℓ,hℓ,hg⟩ := hE a ha
    obtain ⟨i,j,hs⟩ := Packing.select_label hu hx
    have hij : (i,j) ∈ pairs := mem_filter.mpr ⟨mem_univ _,hs.1⟩
    exact ⟨((i,j),form i (B a)), mem_product.mpr
      ⟨hij,mem_possible hp hℓ hg hb i⟩,rfl,hs⟩
  have hc : (E.card:ℝ) ≤ ∑ _ ∈ T, nodeCost K ε N p := by
    apply cover_bound E T (fun a s => above B s.1.1 s.1.2 s.2 a) _ hsub
    intro s _ F hF
    exact fibre_bound hu hM (hB.mono fun _ ha => (hF _ ha).1)
      (fun _ ha => hE _ (hF _ ha).1) hK hcap h₃ s.1.1 s.1.2 s.2
      (fun _ ha => (hF _ ha).2)
  rw [sum_const, nsmul_eq_mul, show T = pairs ×ˢ possible p (radius C τ N) from rfl, card_product, card_pairs, Nat.cast_mul,
    Nat.cast_ofNat] at hc
  apply hc.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (possible_card hD hp _) (by norm_num)) (by unfold nodeCost; positivity)

end TwoMarked.Projection
#print axioms TwoMarked.Projection.prime_bound

