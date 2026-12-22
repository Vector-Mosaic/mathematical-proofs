import ProjectionFlags

/-! # Counting all images in the determinant projection

The balanced chart is indexed by two residues. Forgetting those residues
after taking the union can only decrease the number of possible images.
-/
noncomputable section
namespace TwoMarked.Projection
open Finset Bidegree Orbit
open scoped Classical

variable {p : ℕ} [NeZero p] {R : ℝ}

def DualEstimate (C : ℕ) : Prop :=
  ∀ {p : ℕ}, p.Prime → ∀ {α : Type} (P : Finset α) (x y : α → ℤ),
    Set.InjOn (fun i => ((x i : ZMod p), (y i : ZMod p))) ↑P →
    (∀ i ∈ P, Balanced p (x i) ∧ Balanced p (y i)) →
    ∑ i ∈ P, (shortDual p (x i) (y i) (dualRadius p)).card ≤ C * p^2

def lines (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  univ.filter fun s => Balanced p s.1.val ∧ Balanced p s.2.val

def possible (p : ℕ) [NeZero p] (R : ℝ) : Finset Form :=
  (lines p).biUnion fun s => box p s.1.val s.2.val ⌊8 * R^2⌋₊

theorem mem_possible (hp : p.Prime) {ℓ : Flags.Flag p} (h : Flags.Balanced ℓ)
    {B : Mat ℤ} (hB : pack B ∈ Flags.L ℓ) (hb : ∀ i j, |(B i j:ℝ)| ≤ R)
    (i : Fin 2) : form i B ∈ possible p R := by
  refine mem_biUnion.mpr ⟨((ℓ 0).getD 0, (ℓ (![1,2] i)).getD 0), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, line_balanced hp.one_lt h 0, line_balanced hp.one_lt h _⟩
  · exact mem_box.mpr ⟨form_bound hb i, jet_form hp.one_lt h hB i⟩

theorem possible_card_nat {C : ℕ} (h : DualEstimate C) (hp : p.Prime) (R : ℝ) :
    (possible p R).card * p^2 ≤
      C * (4 * 4000^9) * (⌊8 * R^2⌋₊^9 + p^4 * p.sqrt) := by
  let x : ZMod p × ZMod p → ℤ := fun s => s.1.val
  let y : ZMod p × ZMod p → ℤ := fun s => s.2.val
  have hinj : Set.InjOn (fun i => ((x i : ZMod p),(y i : ZMod p))) ↑(lines p) := by
    intro i _ j _ hij
    simpa [x,y] using hij
  have hb := h hp (lines p) x y hinj (fun _ hi => (mem_filter.mp hi).2)
  unfold possible
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  refine projection_bound (lines p) x y hp.two_le ⌊8 * R^2⌋₊ (fun _ => 0)
    (fun s => box p (x s) (y s) ⌊8 * R^2⌋₊) ?_ C hb
  intro i _ f hf
  simpa using mem_box.mp hf

def cost (C : ℕ) : ℝ := ((C * (4 * 4000^9) : ℕ):ℝ)

theorem possible_card {C : ℕ} (h : DualEstimate C) (hp : p.Prime) (R : ℝ) :
    ((possible p R).card : ℝ) ≤ cost C *
      ((8*R^2)^9 / (p:ℝ)^2 + (p:ℝ)^(2.5:ℝ)) := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hf : (⌊8*R^2⌋₊:ℝ) ≤ 8*R^2 := Nat.floor_le (by positivity)
  have hk : (p.sqrt:ℝ) ≤ (p:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) hn.le).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le p
  have hg : ((possible p R).card:ℝ) * (p:ℝ)^2 ≤ cost C *
      ((⌊8*R^2⌋₊:ℝ)^9 + (p:ℝ)^4 * (p.sqrt:ℝ)) := by
    unfold cost
    exact_mod_cast possible_card_nat h hp R
  have he : (p:ℝ)^(2.5:ℝ) * (p:ℝ)^2 = (p:ℝ)^4 * (p:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_natCast (p:ℝ) 2, ← Real.rpow_natCast (p:ℝ) 4, ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne'), he]
  exact hg.trans (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (by positivity) hf _)
    (mul_le_mul_of_nonneg_left hk (by positivity))) (by unfold cost; positivity))

end TwoMarked.Projection

