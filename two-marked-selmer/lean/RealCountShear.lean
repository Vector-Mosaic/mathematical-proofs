import RealCountLifts
import RealCountShape

/-! # Distinct lower shears on a regular integral tensor -/
open Matrix Finset
noncomputable section
namespace TwoMarked.RealCount

open QuarticGap Orbit

def lower (u : ℤ) : Orbit.Small ℤ := !![1,0;u,1]

@[simp] theorem lower_det (u : ℤ) : (lower u).det = 1 := by
  simp [lower, det_fin_two]

theorem lower_mul (u v : ℤ) : lower (u + v) = lower u * lower v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower,Matrix.mul_apply, Fin.sum_univ_two]

def shift (u : Fin 4 → ℤ) : G' ℤ :=
  ⟨fun i => lower (u i), by simp [factor]⟩

@[simp] theorem shift_zero : shift 0 = 1 := by
  ext1
  funext i
  ext r c
  fin_cases r <;> fin_cases c <;> simp [shift,lower]

theorem shift_add (u v : Fin 4 → ℤ) : shift (u + v) = shift u * shift v := by
  ext1
  funext i
  exact lower_mul (u i) (v i)

theorem shift_inj : Function.Injective shift := by
  intro u v h
  funext i
  exact congrArg (fun g : G' ℤ => g.val i 1 0) h

theorem shift_free {X : Type} [MulAction (G' ℤ) X] {x : X}
    (hfin : (MulAction.stabilizer (G' ℤ) x : Set (G' ℤ)).Finite) :
    Function.Injective (fun u => shift u • x) := by
  intro u v h
  have he : shift (u-v) • x = x := by
    change shift u • x = shift v • x at h
    rw [sub_eq_neg_add, shift_add, mul_smul, h, ← mul_smul, ← shift_add,
      neg_add_cancel,shift_zero,one_smul]
  by_contra hne
  let f (k : ℕ) := shift ((k : ℤ) • (u-v))
  have hinj : Function.Injective f := by
    intro k l hkl
    exact_mod_cast (smul_left_inj (R := ℤ) (sub_ne_zero.mpr hne)).mp (shift_inj hkl)
  apply hfin.not_infinite
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k,rfl⟩
  apply MulAction.mem_stabilizer_iff.mpr
  induction k with
  | zero => simp [f]
  | succ n ih =>
    simp only [f, Nat.cast_add, Nat.cast_one, add_smul, one_smul, shift_add, mul_smul, he]
    exact ih

def realMat (B : Mat ℤ) : Mat ℝ := (algebraMap ℤ ℝ).mapMatrix B

def Regular (B : Mat ℤ) : Prop := ∀ i, disc (quarticOf (realMat B) i) ≠ 0

theorem integral_shift_free {B : Mat ℤ} (h : Regular B) :
    Function.Injective (fun u => shift u • B) := by
  intro u v hEq
  apply shift_free (regular_stabilizer_finite h)
  exact (G'.map_smul (algebraMap ℤ ℝ) (shift u) B).symm.trans
    ((congrArg realMat hEq).trans (G'.map_smul (algebraMap ℤ ℝ) (shift v) B))

def param (n : Shape) : Fin 4 → ℤ := fun i => n i

def bit (s : Index) (i : Fin 4) : Fin 2 := if i ∈ s then 1 else 0

def pos (s : Index) : Fin 4 × Fin 4 :=
  (coord (bit s 0, bit s 1), coord (bit s 2, bit s 3))

def subsetOf (r c : Fin 4) : Index :=
  univ.filter fun i => ![hi r, lo r, hi c, lo c] i = 1

theorem pos_subsetOf (r c : Fin 4) : pos (subsetOf r c) = (r,c) := by
  revert r c
  decide

def coef {R : Type} (B : Mat R) (s : Index) : R := B (pos s).1 (pos s).2

theorem coef_inj {R : Type} : Function.Injective (coef (R := R)) := by
  intro B C h
  ext r c
  simpa [coef,pos_subsetOf] using congrFun h (subsetOf r c)

def shearImage {X : Type} (B : X → Mat ℤ) (p : X × Shape) : Index → ℤ :=
  coef (shift (param p.2) • B p.1)

theorem shear_image_inj {X : Type} (B : X → Mat ℤ) (S : Finset X) (j : Shape)
    (hreg : ∀ x ∈ S, Regular (B x))
    (hdist : ∀ x ∈ S, ∀ y ∈ S, ∀ g : G' ℤ, g • B x = B y → x = y) :
    Set.InjOn (shearImage B) ↑(S ×ˢ shears j) := by
  rintro ⟨x,n⟩ hx ⟨y,m⟩ hy h
  obtain ⟨hx',_⟩ := mem_product.mp hx
  obtain ⟨hy',_⟩ := mem_product.mp hy
  have he : shift (param n) • B x = shift (param m) • B y := coef_inj h
  have heq : x = y := hdist _ hx' _ hy' ((shift (param m))⁻¹ * shift (param n)) (by
    rw [mul_smul, he, inv_smul_smul])
  subst y
  have hnm := integral_shift_free (hreg x hx') he
  exact Prod.ext rfl (funext fun i => Int.ofNat_inj.mp (congrFun hnm i))


@[simp] theorem coef_base (u : Fin 4 → ℤ) (B : Mat ℤ) :
    coef (shift u • B) ∅ = coef B ∅ := by
  change transform (fun i => lower (u i)) B 0 0 = B 0 0
  simp [transform, Matrix.mul_apply,Fin.sum_univ_four,pair,hi,lo,lower,Function.swap]

theorem coef_singleton (u : Fin 4 → ℤ) (B : Mat ℤ) (i : Fin 4) :
    coef (shift u • B) {i} = coef B {i} + u i * coef B ∅ := by
  fin_cases i <;> simp [coef,pos,coord,bit,G'.smul_def,shift,transform,Matrix.mul_apply,
    Fin.sum_univ_four,pair,hi,lo,lower,Function.swap] <;> ring

end TwoMarked.RealCount


