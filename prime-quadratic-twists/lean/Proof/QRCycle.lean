import KDCycle

/-!
# A cocycle for two cyclic derivatives

A path from the origin to the two rotation indices contributes a corrected
partial sum in each direction. The trace relations make the two sums periodic.
Their mixed differences agree pointwise, so the two orders of travel give the
same answer even on a coefficient group with torsion.
-/

namespace PrimeTwists.Descent

namespace GridCycle

variable {A : Type*} [AddCommGroup A] {n r : ℕ} [NeZero n] [NeZero r]
  {m k l : ℕ} {a a' b d : ℤ}

private def seg (u : ZMod n → A) (x : ZMod n) : A :=
  ∑ i ∈ Finset.range x.val, u i

open Fin.CommRing in
private theorem seg_add (u v : ZMod n → A) (e : AddAut A) (x x' : ZMod n)
    (hu : ∑ i, u i = 0) (he : ∀ i, e (v i) = u (x + i)) :
    seg u (x + x') = seg u x + e (seg v x') := by
  have ht : ∑ i ∈ Finset.range n, u i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans (Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ u ?_) hu
    intro i
    change u (i.val : ZMod n) = u (ZMod.finEquiv n i)
    rw [← map_natCast (ZMod.finEquiv n), Fin.cast_val_eq_self]
  let s (t : ℕ) := ∑ i ∈ Finset.range t, u i
  have hper : Function.Periodic s n := by
    intro t
    simp only [s, Nat.add_comm t n, Finset.sum_range_add, ht, Nat.cast_add,
      ZMod.natCast_self, zero_add]
  have hmod (t : ℕ) : s (t % n) = s t := by
    have h := hper.nat_mul (t / n) (t % n)
    rw [Nat.cast_id, Nat.mul_comm _ n, Nat.mod_add_div] at h
    exact h.symm
  change s (x + x').val = _
  rw [ZMod.val_add, hmod]
  simp only [s, seg, Finset.sum_range_add, Nat.cast_add, ZMod.natCast_zmod_val, map_sum, he]

/-- A shifted cyclic derivative. -/
private def deriv (u : ZMod n → A) (x : ZMod n) : A :=
  Cycle.beta (fun i => u (x+i))

private theorem deriv_shift (u : ZMod n → A) (x : ZMod n) :
    deriv u x - deriv u 0 = ∑ i ∈ Finset.range x.val, (n • u i - ∑ j, u j) := by
  simpa only [deriv, ZMod.natCast_zmod_val, zero_add] using Cycle.beta_shift u x.val

omit [NeZero n] [NeZero r] in
private theorem mixed {X Y Z T : A}
    (hn : n = m * k) (hr : r = m * l) (ha : a = (m : ℤ) * b) (ha' : a' = (m : ℤ) * d) :
    k • (r • X - a' • Y) - b • (r • Z - a' • T) =
      l • (n • X - a • Z) - d • (n • Y - a • T) := by
  rw [hn, hr, ha, ha']
  module

private def edge (k : ℕ) (b : ℤ) (β : ZMod n → ZMod r → A)
    (γ : ZMod r → A) (y : ZMod r) (i : ZMod n) : A :=
  k • deriv (β i) y - b • deriv γ y

private def total (β : ZMod n → ZMod r → A) (x : ZMod n) (y : ZMod r) : A :=
  deriv (fun i => deriv (β i) y) x

private theorem total_flip (β : ZMod n → ZMod r → A) (x : ZMod n) (y : ZMod r) :
    total (Function.swap β) y x = total β x y := by
  simp only [total, deriv, Cycle.beta, Function.swap, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

variable {β : ZMod n → ZMod r → A} {γ : ZMod r → A} {α : ZMod n → A} {Y : A}

private theorem deriv_sum (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (y : ZMod r) :
    ∑ i, deriv (β i) y = a • deriv γ y := by
  unfold deriv Cycle.beta
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_nsmul, h₁, smul_comm]

private theorem edge_sum (hn : n = m * k) (ha : a = (m : ℤ) * b)
    (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (y : ZMod r) :
    ∑ i, edge k b β γ y i = 0 :=
  Cycle.cycle_sum hn ha (deriv_sum h₁ y)

private theorem edge_integral (hn : n = m * k) (ha : a = (m : ℤ) * b)
    (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (x : ZMod n) (y : ZMod r) :
    m • seg (edge k b β γ y) x = total β x y - total β 0 y := by
  rw [total, total, deriv_shift, seg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edge, smul_sub, ← mul_smul, ← hn, deriv_sum h₁, ha, mul_smul, Nat.cast_smul_eq_nsmul]

omit [NeZero n] in
private theorem edge_shift (e : AddAut A) (x : ZMod n) (y : ZMod r)
    (hβ : ∀ i j, e (β i j) = β (x + i) (y + j))
    (hγ : ∀ j, e (γ j) = γ (y + j)) (t : ZMod r) (i : ZMod n) :
    e (edge k b β γ t i) = edge k b β γ (y + t) (x + i) := by
  simp only [edge, deriv, Cycle.beta, map_sub, map_nsmul, map_zsmul, map_sum, hβ, hγ,
    add_assoc]

private theorem total_shift (e : AddAut A) (x : ZMod n) (y : ZMod r)
    (hβ : ∀ i j, e (β i j) = β (x + i) (y + j)) :
    e (total β 0 0) = total β x y := by
  simp only [total, deriv, Cycle.beta, map_nsmul, map_sum, hβ, zero_add]

omit [NeZero n] in
private theorem seg_diff (hsγ : ∑ j, γ j = a' • Y)
    (h₂ : ∀ i, (∑ j, β i j) = a' • α i) (x : ZMod n) (y : ZMod r) :
    seg (edge k b β γ y) x - seg (edge k b β γ 0) x =
      ∑ i ∈ Finset.range x.val, ∑ j ∈ Finset.range y.val,
        (k • (r • β i j - a' • α i) - b • (r • γ j - a' • Y)) := by
  rw [seg, seg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edge, edge, sub_sub_sub_comm, ← smul_sub, ← smul_sub, deriv_shift, deriv_shift,
    h₂, hsγ, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]

/-- The two orders of cyclic summation give the same path integral. The proof uses
the mixed difference at each cell, so no cancellation of the integer m is needed. -/
private theorem rectangle
    (hn : n = m * k) (hr : r = m * l) (ha : a = (m : ℤ) * b) (ha' : a' = (m : ℤ) * d)
    (hsα : ∑ i, α i = a • Y) (hsγ : ∑ j, γ j = a' • Y)
    (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (h₂ : ∀ i, (∑ j, β i j) = a' • α i)
    (x : ZMod n) (y : ZMod r) :
    seg (edge k b β γ 0) x + seg (edge l d (Function.swap β) α x) y =
      seg (edge l d (Function.swap β) α 0) y + seg (edge k b β γ y) x := by
  have h :
      seg (edge k b β γ y) x - seg (edge k b β γ 0) x =
      seg (edge l d (Function.swap β) α x) y - seg (edge l d (Function.swap β) α 0) y := by
    rw [seg_diff hsγ h₂, seg_diff (β := Function.swap β) hsα h₁, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mixed hn hr ha ha'
  rw [add_comm, add_comm (seg (edge l d (Function.swap β) α 0) y)]
  exact (sub_eq_sub_iff_add_eq_add.mp h).symm

private def path (k l : ℕ) (b d : ℤ) (α : ZMod n → A) (γ : ZMod r → A)
    (β : ZMod n → ZMod r → A) (x : ZMod n) (y : ZMod r) : A :=
  seg (edge k b β γ 0) x + seg (edge l d (Function.swap β) α x) y

private theorem path_add
    (hn : n = m * k) (hr : r = m * l) (ha : a = (m : ℤ) * b) (ha' : a' = (m : ℤ) * d)
    (hsα : ∑ i, α i = a • Y) (hsγ : ∑ j, γ j = a' • Y)
    (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (h₂ : ∀ i, (∑ j, β i j) = a' • α i)
    (e : AddAut A) (x x' : ZMod n) (y y' : ZMod r)
    (hα : ∀ i, e (α i) = α (x + i)) (hγ : ∀ j, e (γ j) = γ (y + j))
    (hβ : ∀ i j, e (β i j) = β (x + i) (y + j)) :
    path k l b d α γ β (x+x') (y+y') =
      path k l b d α γ β x y + e (path k l b d α γ β x' y') := by
  have hp := seg_add _ (edge k b β γ 0) e x x' (edge_sum hn ha h₁ y)
    (fun i => by simpa only [add_zero] using edge_shift (k := k) (b := b) e x y hβ hγ 0 i)
  have hq := seg_add _ (edge l d (Function.swap β) α x') e y y'
    (edge_sum (β := Function.swap β) hr ha' h₂ (x + x'))
    (edge_shift e y x (fun j i => hβ i j) hα x')
  have hrect := rectangle hn hr ha ha' hsα hsγ h₁ h₂
  unfold path
  rw [hq, ← add_assoc, hrect, hp, ← add_assoc, ← hrect, map_add, add_assoc]

private theorem path_integral
    (hn : n = m * k) (hr : r = m * l) (ha : a = (m : ℤ) * b) (ha' : a' = (m : ℤ) * d)
    (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (h₂ : ∀ i, (∑ j, β i j) = a' • α i)
    (x : ZMod n) (y : ZMod r) :
    m • path k l b d α γ β x y = total β x y - total β 0 0 := by
  rw [path, smul_add, edge_integral hn ha h₁,
    edge_integral (β := Function.swap β) hr ha' h₂, total_flip β x y, total_flip β x 0]
  abel

end GridCycle

open GridCycle in
/-- The double derivative cocycle for a grid with given row and column traces.
On the kernel of the first rotation it is exactly the one-prime cocycle of
the second rotation on the first derivatives. In particular it vanishes on
the common kernel. No generator lifts or independence of the rotations are needed. -/
theorem grid_cocycle {H A : Type*} [Group H] [TopologicalSpace H] [AddCommGroup A]
    {n r : ℕ} [NeZero n] [NeZero r]
    (δ : H →* Multiplicative (ZMod n)) (ε : H →* Multiplicative (ZMod r))
    (ρ : H →* Multiplicative (AddAut A)) (m k l : ℕ) (a a' b d : ℤ)
    (Y : A) (α : ZMod n → A) (γ : ZMod r → A) (β : ZMod n → ZMod r → A)
    (hδ : IsLocallyConstant δ) (hε : IsLocallyConstant ε)
    (hn : n = m * k) (hr : r = m * l) (ha : a = (m : ℤ) * b) (ha' : a' = (m : ℤ) * d)
    (_hY : ∀ g, (ρ g).toAdd Y = Y)
    (hα : ∀ g i, (ρ g).toAdd (α i) = α ((δ g).toAdd + i)) (hsα : ∑ i, α i = a • Y)
    (hγ : ∀ g j, (ρ g).toAdd (γ j) = γ ((ε g).toAdd + j)) (hsγ : ∑ j, γ j = a' • Y)
    (hβ : ∀ g i j, (ρ g).toAdd (β i j) = β ((δ g).toAdd + i) ((ε g).toAdd + j))
    (h₁ : ∀ j, (∑ i, β i j) = a • γ j) (h₂ : ∀ i, (∑ j, β i j) = a' • α i) :
    ∃ (f : H → A) (B : A), IsLocallyConstant f ∧
      (∀ g h, f (g * h) = f g + (ρ g).toAdd (f h)) ∧
      (∀ g, m • f g = (ρ g).toAdd B - B) ∧
      ∀ g, δ g = 1 → f g =
        Cycle.f ε l d (fun j => Cycle.beta (fun i => β i j)) (Cycle.beta α) g := by
  refine ⟨fun g => path k l b d α γ β (δ g).toAdd (ε g).toAdd, total β 0 0, ?_, ?_, ?_, ?_⟩
  · exact hδ.comp₂ hε fun x y => path k l b d α γ β x.toAdd y.toAdd
  · intro g h
    simp only [map_mul, toAdd_mul]
    exact path_add hn hr ha ha' hsα hsγ h₁ h₂ _ _ _ _ _ (hα g) (hγ g) (hβ g)
  · intro g
    dsimp only
    rw [path_integral hn hr ha ha' h₁ h₂, total_shift _ _ _ (hβ g)]
  · intro g hg
    simp [path, hg, seg, edge, GridCycle.deriv, Function.swap, Cycle.f]

#print axioms grid_cocycle

end PrimeTwists.Descent
