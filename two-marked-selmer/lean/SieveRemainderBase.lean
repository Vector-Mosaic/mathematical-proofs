import MaskShapes
import GlueExceptional
import TransferenceBridge

/-! The three losses in the sieve on the representatives actually chosen
for each mask. This partition applies before taking a limit. -/
open Filter Topology Finset TwoMarked.Glue TwoMarked.Orbit TwoMarked.Flags
open scoped Classical
noncomputable section
namespace TwoMarked.Mask

set_option maxHeartbeats 900000

variable {q P N : ℕ} {F : Finset Label} {C τ K : ℝ} {a : Item}

def far (o : IntegralOrbit) (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ N < p^84 ∧ exceptional o p

namespace Shapes
variable (s : Shapes q P F C)

def discard (τ : ℝ) (N : ℕ) : Finset Item := (group q P F).filter fun a =>
  RealCount.coef (s.B a) ∅ = 0 ∨ (Flags.size N)^τ < (RealCount.D (s.j a):ℝ) ∨ far a.2 N

def cusp := (group q P F).filter fun a => RealCount.coef (s.B a) ∅ = 0

def deep (τ : ℝ) (N : ℕ) := (group q P F).filter fun a =>
  RealCount.coef (s.B a) ∅ ≠ 0 ∧ (Flags.size N)^τ < (RealCount.D (s.j a):ℝ)

def bad (τ : ℝ) (N : ℕ) := (group q P F).filter fun a =>
  (RealCount.D (s.j a):ℝ) ≤ (Flags.size N)^τ ∧ far a.2 N

theorem discard_bound (τ : ℝ) (N : ℕ) :
    (s.discard τ N).card ≤ s.cusp.card + (s.deep τ N).card + (s.bad τ N).card := by
  have h : s.discard τ N ⊆ (s.cusp ∪ s.deep τ N) ∪ s.bad τ N := by
    intro a ha
    simp only [discard,mem_filter] at ha
    simp only [cusp,deep,bad,mem_union,mem_filter,ha.1,true_and]
    rcases ha.2 with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (or_iff_not_imp_left.mpr fun hn => ⟨hn,h⟩)
    · by_cases hd : (Flags.size N)^τ < (RealCount.D (s.j a):ℝ)
      · exact Or.inl (or_iff_not_imp_left.mpr fun hn => ⟨hn,hd⟩)
      exact Or.inr ⟨le_of_not_gt hd,h⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem cusp_bound : (s.cusp.card:ℝ) ≤ RealCount.cuspCost C := by
  have hi : s.cusp ⊆ group q P F := filter_subset _ _
  exact (s.family.restrict hi).cusp_upper (fun _ hx => (mem_filter.mp hx).2)
    (fun x hx => s.no_root x (hi hx))

theorem deep_bound (τ : ℝ) (hN : 0 < N) :
    ((s.deep τ N).card:ℝ) ≤ 3^16 * (16*C)^16 / (Flags.size N)^τ * 16 := by
  have hi : s.deep τ N ⊆ group q P F := filter_subset _ _
  exact (s.family.restrict hi).main_tail (fun _ hx => (mem_filter.mp hx).2.1)
    (by unfold Flags.size; positivity) (fun _ hx => (mem_filter.mp hx).2.2.le)


end Shapes

abbrev orbitScale (K : ℝ) (N : ℕ) := K * max 1 ((N:ℝ)^(1/24:ℝ))

theorem scale_eq (K : ℝ) (hN : 1 ≤ Flags.size N) :
    orbitScale K N = K * Flags.size N^((1:ℝ)/2) := by
  have he : (N:ℝ)^(1/24:ℝ) = (Flags.size N)^((1:ℝ)/2) := by
    rw [Flags.size,← Real.rpow_mul (by positivity)]
    norm_num
  rw [orbitScale,he,max_eq_right (Real.one_le_rpow hN (by norm_num))]

theorem prime_above {p : ℕ} (h : N < p^84) :
    ⌊Flags.size N^((1:ℝ)/7)⌋₊ < p := by
  have hp : Flags.size N^((1:ℝ)/7) < (p:ℝ) := by
    by_contra! hle
    have he := pow_le_pow_left₀ (by positivity) hle 84
    rw [Flags.size, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show ((1:ℝ)/12*(1/7))*↑(84:ℕ) = 1 by norm_num, Real.rpow_one] at he
    apply h.not_ge
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow]
    exact he
  exact Nat.floor_lt (by unfold Flags.size; positivity) |>.mpr hp

namespace Shapes
variable (s : Shapes q P F (orbitScale K N))

theorem shape_bound (ha : a ∈ group q P F) (hN : 1 ≤ Flags.size N) (hτ : 0 ≤ τ)
    (hd : (RealCount.D (s.j a):ℝ) ≤ (Flags.size N)^τ) :
    ∀ i j, |(s.B a i j : ℝ)| ≤ Moving.radius K τ N := by
  have hc := zero_lt_one.trans_le s.family.positive
  intro i j
  apply (RealCount.in_box hc (s.family.bound a ha) i j).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (hd.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith : τ ≤ 4*τ))) hc.le)
  rw [scale_eq K hN,Moving.radius,Real.rpow_add (zero_lt_one.trans_le hN),mul_assoc]

theorem kept_bound (ha : a ∈ group q P F) (hN : 1 ≤ Flags.size N) (hτ : 0 ≤ τ)
    (hk : a ∉ s.discard τ N) :
    ∀ i j, |(s.B a i j : ℝ)| ≤ Moving.radius K τ N :=
  s.shape_bound ha hN hτ (le_of_not_gt fun hd =>
    hk (mem_filter.mpr ⟨ha,Or.inr (Or.inl hd)⟩))

theorem bad_image (hN : 1 ≤ Flags.size N) (hτ : 0 ≤ τ) (B : Mat ℤ)
    (hB : B ∈ (s.bad τ N).image s.B) :
    (∀ i j, (B i j).natAbs ≤ ⌊Moving.radius K τ N⌋₊) ∧
      ∃ p : ℕ, p.Prime ∧ ⌊Flags.size N^((1:ℝ)/7)⌋₊ < p ∧
        GeometricSieve.Exceptional ((Int.castRingHom (ZMod p)).mapMatrix B) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
  obtain ⟨ha',hd,p,hp,hn,he⟩ := mem_filter.mp ha
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨fun i j => Nat.le_floor ?_, p,hp,prime_above hn,(exceptional_iff (s.rep a ha') p).mp he⟩
  simpa using s.shape_bound ha' hN hτ hd i j

end Shapes
end TwoMarked.Mask
