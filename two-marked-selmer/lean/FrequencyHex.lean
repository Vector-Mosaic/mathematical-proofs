import Mathlib
import TwoMarked

/-! # Integer heights and the hexagon of marked abscissas

The singularity condition is absent here. In particular, translating a label by
a bounded amount need not preserve its discriminant. -/

noncomputable section
open Finset Filter Topology
namespace TwoMarked.Frequency

abbrev Residues (M : ℕ) := ZMod M × ZMod M × ZMod M × ZMod M

def residue (M : ℕ) (x : Label) : Residues M :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2)

theorem cardinal_residues (M : ℕ) [NeZero M] : Fintype.card (Residues M) = M ^ 4 := by
  simp only [Residues, Fintype.card_prod, ZMod.card]
  ring

def hex (C : ℕ) : Finset (ℤ × ℤ) :=
  (box C ×ˢ box C).filter (fun x => (-x.1 - x.2).natAbs ≤ C)

theorem mem_hex {C : ℕ} {x : ℤ × ℤ} : x ∈ hex C ↔
    x.1.natAbs ≤ C ∧ x.2.natAbs ≤ C ∧ (-x.1 - x.2).natAbs ≤ C := by
  simp only [hex, mem_filter, mem_product, mem_box, and_assoc]

private def wedge (C : ℕ) :=
  Icc (1 : ℤ) C ×ˢ Icc (-(C : ℤ)) (0 : ℤ)

private def turn (x : ℤ × ℤ) := (x.2, -x.1 - x.2)
private def back (x : ℤ × ℤ) := (-x.1 - x.2, x.1)

private lemma turn_back : Function.LeftInverse turn back := by
  intro x
  simp [back, turn]

private lemma back_turn : Function.LeftInverse back turn := by
  intro x
  dsimp [back, turn]
  congr 1
  omega

private lemma turn_mem {x : ℤ × ℤ} {C : ℕ} :
    x ∈ (wedge C).image turn ↔ back x ∈ wedge C := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rwa [back_turn y]
  · intro h
    exact mem_image.mpr ⟨back x, h, turn_back x⟩

private lemma back_mem {x : ℤ × ℤ} {C : ℕ} :
    x ∈ (wedge C).image back ↔ turn x ∈ wedge C := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rwa [turn_back y]
  · intro h
    exact mem_image.mpr ⟨turn x, h, back_turn x⟩

/-- Among a nonzero circular triple summing to zero there is exactly one
positive entry followed by a nonpositive entry. This partitions the hexagon
into three rectangles and the origin. -/
theorem card_hex (C : ℕ) : (hex C).card = 3 * C * (C + 1) + 1 := by
  have hwed : (wedge C).card = C * (C + 1) := by
    simp only [wedge, card_product, Int.card_Icc]
    congr 1 <;> omega
  have hhex : hex C = insert (0,0)
      (wedge C ∪ ((wedge C).image turn ∪ (wedge C).image back)) := by
    ext ⟨r,s⟩
    simp only [mem_hex, mem_insert, mem_union, turn_mem, back_mem, Prod.mk.injEq]
    simp only [turn, back, wedge, mem_product, mem_Icc]
    omega
  have hz : (0,0) ∉ wedge C ∪ ((wedge C).image turn ∪ (wedge C).image back) := by
    simp only [mem_union, turn_mem, back_mem]
    simp [turn, back, wedge]
  have hd : Disjoint (wedge C) ((wedge C).image turn ∪ (wedge C).image back) := by
    rw [disjoint_left]
    rintro ⟨r,s⟩
    simp only [mem_union, turn_mem, back_mem]
    simp only [turn, back, wedge, mem_product, mem_Icc]
    omega
  have he : Disjoint ((wedge C).image turn) ((wedge C).image back) := by
    rw [disjoint_left]
    rintro ⟨r,s⟩
    simp only [turn_mem, back_mem]
    simp only [turn, back, wedge, mem_product, mem_Icc]
    omega
  rw [hhex, card_insert_of_notMem hz, card_union_of_disjoint hd, card_union_of_disjoint he,
    card_image_of_injective _ back_turn.injective, card_image_of_injective _ turn_back.injective,
    hwed]
  ring

def raw (H : ℕ) : Finset Label :=
  box H ×ˢ (box (H^3) ×ˢ hex (H^2))

theorem mem_raw {H : ℕ} {x : Label} : x ∈ raw H ↔
    x.1.natAbs ≤ H ∧ x.2.1.natAbs ≤ H^3 ∧ x.2.2.1.natAbs ≤ H^2 ∧
    x.2.2.2.natAbs ≤ H^2 ∧ (third x).natAbs ≤ H^2 := by
  simp only [raw, mem_product, mem_box, mem_hex, third]

theorem card_box (H : ℕ) : (box H).card = 2 * H + 1 := by
  rw [box, Int.card_Icc]
  omega

theorem card_raw (H : ℕ) : (raw H).card =
    (2 * H + 1) * ((2 * H ^ 3 + 1) * (3 * H ^ 2 * (H ^ 2 + 1) + 1)) := by
  rw [raw, card_product, card_product, card_box, card_box, card_hex]

theorem family_subset_below (N : ℕ) : family (Nat.nthRoot 12 N) ⊆ below Set.univ N := by
  intro x hx
  obtain ⟨hh, hd⟩ := mem_height.mp hx
  exact mem_below.mpr ⟨Set.mem_univ _, hh.trans (Nat.pow_nthRoot_le (Or.inl (by decide))), hd⟩

theorem below_subset_raw (N : ℕ) : below Set.univ N ⊆ raw (Nat.nthRoot 12 N + 1) := by
  intro x hx
  obtain ⟨_,hh,hd⟩ := mem_below.mp hx
  have hx' : x ∈ family (Nat.nthRoot 12 N + 1) :=
    mem_height.mpr ⟨hh.trans (Nat.lt_pow_nthRoot_add_one (by decide) N).le, hd⟩
  obtain ⟨ha,hb,hr,hs,hh,_⟩ := mem_family.mp hx'
  exact mem_raw.mpr ⟨ha,hb,hr,hs,hh⟩

end TwoMarked.Frequency
