import MaskWindow
import RealCountCusp

/-! # One representative of every integral orbit in a finite mask -/

noncomputable section
open TwoMarked.Orbit TwoMarked.Glue
open scoped Classical
namespace TwoMarked.Mask

structure Shapes (q P : ℕ) (F : Finset Label) (C : ℝ) where
  j : Item → RealCount.Shape
  B : Item → Orbit.Mat ℤ
  family : RealCount.ReducedFamily (group q P F) j B C
  rep : ∀ a ∈ group q P F, Glue.integralOrbit (B a) = a.2
  no_root : ∀ a ∈ group q P F, RealCount.NoFirstRoot (B a)
  height : ∀ a ∈ group q P F, ∀ i, (2:ℝ)^j a i ≤ C

variable {q P : ℕ} {x : Label} {o : IntegralOrbit} {F : Finset Label} {C : ℝ}

theorem item_injective {a b : Item} (ha : a ∈ group q P F) (hb : b ∈ group q P F)
    (he : a.2 = b.2) : a = b := by
  obtain ⟨x,o⟩ := a
  obtain ⟨y,r⟩ := b
  change o = r at he
  subst r
  exact congrArg (fun z => (⟨z,o⟩ : Item))
    (unique_label (mem_group.mp ha).2 (mem_group.mp hb).2)

theorem Shapes.injective (s : Shapes q P F C) :
    Set.InjOn s.B (group q P F) := by
  intro a ha b hb he
  exact item_injective ha hb ((s.rep a ha).symm.trans
    ((congrArg integralOrbit he).trans (s.rep b hb)))

end TwoMarked.Mask
