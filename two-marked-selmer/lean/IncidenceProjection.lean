import GeometricSieve
import Incidence

/-!
# Counting accidental reductions

All primes in an actual occurrence are counted. The monic equations
control the pairs where some equation fails in characteristic zero. On
the exact common zero set a fixed list of failed membership tests
may still exclude the tensor in characteristic zero. Its length and
the sizes of its values suffice to count that second set of pairs.
-/
namespace TwoMarked.Incidence
open TwoMarked.GeometricSieve Finset Polynomial
open scoped Classical
noncomputable section

variable {W L D k B : ℕ} {ι : Type*}

/-- The list of eligible exceptional primes of a tuple of failed tests.
Zero entries may be used to pad the list. -/
def exceptions (W : ℕ) (tests : Fin B → ℕ) : Finset ℕ :=
  univ.biUnion fun i => largeDivisors W (tests i)

theorem exceptions_bound (tests : Fin B → ℕ) (hW : 2 ≤ W)
    (hm : ∀ i, tests i ≤ W^L) : (exceptions W tests).card ≤ B*L := by
  have h := card_biUnion_le_card_mul univ (fun i => largeDivisors W (tests i)) L
    (fun i _ => largeDivisors_bound hW (hm i))
  simpa only [exceptions, card_univ, Fintype.card_fin] using h

theorem mem_exceptions {tests : Fin B → ℕ} {p : ℕ} (hp : p.Prime) (hs : W < p)
    (h : ∃ i, tests i ≠ 0 ∧ p ∣ tests i) : p ∈ exceptions W tests := by
  obtain ⟨i,hn,hd⟩ := h
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩,hs⟩⟩

def possibilities (W : ℕ) (a : ℤ) (f : Fin k → Polynomial ℤ)
    (tests : (Fin k → ℕ) → Fin B → ℕ) : Finset ((Fin k → ℕ) × ℕ) :=
  nonexact W a f ∪ ((exactBox W a f).biUnion fun z => {z} ×ˢ exceptions W (tests z))

theorem possibilities_bound (a : ℤ) (f : Fin k → Polynomial ℤ)
    (tests : (Fin k → ℕ) → Fin B → ℕ) (hW : 2 ≤ W)
    (hm : ∀ i, (f i).Monic) (hd : ∀ i, (f i).natDegree ≤ D)
    (hsize : ∀ i, ∀ z ∈ range W, ((f i).eval (a+z)).natAbs ≤ W^L)
    (htest : ∀ z ∈ exactBox W a f, ∀ i, tests z i ≤ W^L) :
    (possibilities W a f tests).card ≤ k*W*L*D^k + D^k*(B*L) := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (nonexact_bound a f hW hm hd hsize) ?_
  refine (card_biUnion_le_card_mul _ _ (B*L) ?_).trans
    (Nat.mul_le_mul_right _ (exactBox_bound a f hm hd))
  intro z hz
  simpa only [card_product, card_singleton, one_mul] using
    (show ({z} ×ˢ exceptions W (tests z)).card ≤ B*L from by
      rw [card_product,card_singleton,one_mul]
      exact exceptions_bound (tests z) hW (htest z hz))

theorem mem_possibilities {a : ℤ} {f : Fin k → Polynomial ℤ} {p : ℕ}
    {tests : (Fin k → ℕ) → Fin B → ℕ} {z : Fin k → ℕ}
    (hz : ∀ i, z i < W) (hp : p.Prime) (hpW : W < p)
    (hdiv : ∀ i, p ∣ ((f i).eval (a+z i)).natAbs)
    (he : (∀ i, (f i).eval (a+z i) = 0) → ∃ i, tests z i ≠ 0 ∧ p ∣ tests z i) :
    (z,p) ∈ possibilities W a f tests := by
  by_cases hn : ∃ i, (f i).eval (a+z i) ≠ 0
  · exact mem_union_left _ (mem_nonexact hz hp hpW hdiv hn)
  push Not at hn
  have h : z ∈ exactBox W a f :=
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_range.mpr (hz i),hn i⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨z,h,mem_product.mpr
    ⟨mem_singleton_self _, mem_exceptions hp hpW (he hn)⟩⟩)

theorem accidental (P : Finset ℕ) (F : ℕ → Finset Tensor)
    (Y : Finset ι) (a : ℤ) (f : ι → Fin k → Polynomial ℤ)
    (tests : ι → (Fin k → ℕ) → Fin B → ℕ) (coord : Tensor → ι × (Fin k → ℕ))
    (hW : 2 ≤ W) (hp : ∀ p ∈ P, p.Prime ∧ W < p)
    (hm : ∀ y ∈ Y, ∀ i, (f y i).Monic)
    (hd : ∀ y ∈ Y, ∀ i, (f y i).natDegree ≤ D)
    (hsize : ∀ y ∈ Y, ∀ i, ∀ z ∈ range W, ((f y i).eval (a+z)).natAbs ≤ W^L)
    (htest : ∀ y ∈ Y, ∀ z ∈ exactBox W a (f y), ∀ i, tests y z i ≤ W^L)
    (hi : Set.InjOn coord ↑(P.biUnion F))
    (hs : ∀ p ∈ P, ∀ x ∈ F p,
      let y := (coord x).1
      let z := (coord x).2
      y ∈ Y ∧ (∀ i, z i < W) ∧ (∀ i, p ∣ ((f y i).eval (a+z i)).natAbs) ∧
        ((∀ i, (f y i).eval (a+z i) = 0) → ∃ i, tests y z i ≠ 0 ∧ p ∣ tests y z i)) :
    ∑ p ∈ P, (F p).card ≤ Y.card * (k*W*L*D^k + D^k*(B*L)) := by
  let u := fun b : Σ _ : ℕ, Tensor => ((coord b.2).1, (coord b.2).2, b.1)
  let S := (P.sigma F).image u
  have hinj : Set.InjOn u ↑(P.sigma F) := by
    rintro ⟨p,x⟩ hx ⟨q,y⟩ hy he
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hx
    obtain ⟨h₃,h₄⟩ := mem_sigma.mp hy
    simp only [u,Prod.mk.injEq] at he
    have hxy := hi (show x ∈ P.biUnion F from mem_biUnion.mpr ⟨p,h₁,h₂⟩)
      (show y ∈ P.biUnion F from mem_biUnion.mpr ⟨q,h₃,h₄⟩)
      (Prod.ext he.1 he.2.1)
    rw [hxy,he.2.2]
  have hsup : ∀ b ∈ S, b.1 ∈ Y ∧ b.2 ∈ possibilities W a (f b.1) (tests b.1) := by
    intro b hb
    obtain ⟨⟨p,x⟩,h,rfl⟩ := mem_image.mp hb
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp h
    obtain ⟨h₃,h₄,h₅,h₆⟩ := hs p h₁ x h₂
    exact ⟨h₃,mem_possibilities h₄ (hp p h₁).1 (hp p h₁).2 h₅ h₆⟩
  rw [← card_sigma, ← card_image_of_injOn hinj, Nat.mul_comm Y.card]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun b hb => (hsup b hb).1) _ ?_
  intro y hy
  refine le_trans (b := (possibilities W a (f y) (tests y)).card) ?_
    (possibilities_bound a (f y) (tests y) hW (hm y hy) (hd y hy) (hsize y hy) (htest y hy))
  apply card_le_card_of_injOn Prod.snd
  · intro b hb
    obtain ⟨h,e⟩ := mem_filter.mp hb
    rw [← e]
    exact (hsup b h).2
  · intro b hb c hc he
    exact Prod.ext ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm) he

end
end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.accidental

