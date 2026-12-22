import BidegreeTransfer

/-!
# Integral count of planes inside a fixed rational hyperplane

Let the primitive normal be (n₁,n₂,n₃,e). The coordinates
uᵢ = e wᵢ - w₄ nᵢ of its exterior product with w determine that
exterior product.  Mod e the vectors u lie in a single cyclic group.
We count them directly, avoiding a choice of real fundamental regions.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

abbrev Triple := Fin 3 → ℤ

def cyclic (e : ℕ) [NeZero e] (n : Triple) : Finset (Residue (Fin 3) e) :=
  univ.image fun a : ZMod e => fun i => a * (n i : ZMod e)

variable {e : ℕ} [NeZero e]

lemma cyclic_card (n : Triple) : (cyclic e n).card ≤ e := by
  exact card_image_le.trans (by simp [ZMod.card])

def planeCoords (e B : ℕ) [NeZero e] (n : Triple) : Finset Triple :=
  (Fintype.piFinset fun _ : Fin 3 => Icc (-(B:ℤ)) B).filter fun u => reduce e u ∈ cyclic e n

lemma mem_plane {B : ℕ} {n u : Triple} :
    u ∈ planeCoords e B n ↔ (∀ i, |u i| ≤ (B:ℤ)) ∧ reduce e u ∈ cyclic e n := by
  simp [planeCoords, Fintype.mem_piFinset, abs_le]

lemma plane_zero (B : ℕ) (n : Triple) :
    (0 : Triple) ∈ planeCoords e B n := by
  apply mem_plane.mpr
  refine ⟨by simp, mem_image.mpr ⟨0,mem_univ _,?_⟩⟩
  ext i
  simp [reduce]

lemma plane_add {B C : ℕ} {n u v : Triple} (hu : u ∈ planeCoords e B n)
    (hv : v ∈ planeCoords e C n) : u+v ∈ planeCoords e (B+C) n := by
  obtain ⟨h₁,h₂⟩ := mem_plane.mp hu
  obtain ⟨h₃,h₄⟩ := mem_plane.mp hv
  apply mem_plane.mpr
  refine ⟨?_,?_⟩
  · intro i
    simp only [Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h₁ i) (h₃ i))
  · obtain ⟨a,_,ha⟩ := mem_image.mp h₂
    obtain ⟨b,_,hb⟩ := mem_image.mp h₄
    apply mem_image.mpr
    refine ⟨a+b,mem_univ _,?_⟩
    funext i
    rw [add_mul]
    exact (congrArg₂ (· + ·) (congrFun ha i) (congrFun hb i)).trans
      (by simp [reduce])

/-- Ordered translates give sharp linear growth even in thin boxes. -/
lemma plane_growth (B C : ℕ) (n : Triple) :
    (planeCoords e B n).card + (planeCoords e C n).card ≤
      (planeCoords e (B+C) n).card + 1 := by
  let S := planeCoords e B n
  let T := planeCoords e C n
  let l : Triple → Lex Triple := toLex
  obtain ⟨s,hs,hmax⟩ := S.exists_max_image l ⟨0, plane_zero B n⟩
  obtain ⟨t,ht,hmin⟩ := T.exists_min_image l ⟨0, plane_zero C n⟩
  let f : Triple → Triple := fun x => x + t
  let g : Triple → Triple := fun y => s + y
  have hdis : Disjoint ((S.erase s).image f) (T.image g) := by
    rw [disjoint_left]
    intro z hz hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy',he⟩ := mem_image.mp hy
    obtain ⟨hx₁,hx₂⟩ := mem_erase.mp hx
    have hlt := lt_of_le_of_ne (hmax x hx₂) (fun e => hx₁ (toLex.injective e))
    have h : l x + l t < l s + l y := add_lt_add_of_lt_of_le hlt (hmin y hy')
    exact h.ne (congrArg l he.symm)
  have hsub : (S.erase s).image f ∪ T.image g ⊆ planeCoords e (B+C) n := by
    intro z hz
    rcases mem_union.mp hz with ha | hb
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact plane_add (mem_erase.mp hx).2 ht
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact plane_add hs hy
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => add_right_cancel h), card_image_of_injective _ (show Function.Injective g from
      fun _ _ h => add_left_cancel h), card_erase_of_mem hs] at h
  change S.card + T.card ≤ _
  omega

lemma plane_iterate (k B : ℕ) (n : Triple) :
    k * (planeCoords e B n).card ≤ (planeCoords e (k*B) n).card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := plane_growth (e:=e) (k*B) B n
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

lemma small_plane_bound {B : ℕ} (hB : 0 < B) (he : 4 * B ≤ e) (n : Triple) :
    (planeCoords e B n).card ≤ 9 * B := by
  let k := e/(4*B)
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * B)).mpr (by simpa)
  have hk' : 4 * B * k ≤ e := Nat.mul_div_le _ _
  have hsmall : 2 * (k * B) < e := by nlinarith
  have hi : Set.InjOn (reduce e) (↑(planeCoords e (k*B) n) : Set Triple) := by
    intro u hu v hv h
    apply reduce_inj h
    intro i
    have h₁ := abs_le.mp ((mem_plane.mp hu).1 i)
    have h₂ := abs_le.mp ((mem_plane.mp hv).1 i)
    apply abs_lt.mpr
    omega
  have h₀ : (planeCoords e (k*B) n).card ≤ e :=
    (card_le_card_of_injOn (reduce e) (fun _ h => (mem_plane.mp h).2) hi).trans (cyclic_card n)
  have h₁ := plane_iterate (e:=e) k B n
  have h₂ : e < 4*B*(k+1) := Nat.lt_mul_div_succ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ hk
  nlinarith


lemma digit_width {B : ℕ} {u v : ℤ} (hu : |u| ≤ (B:ℤ)) (hv : |v| ≤ (B:ℤ))
    (he : (u+B).toNat / e = (v+B).toNat / e) :
    |u-v| < (e:ℤ) := by
  have h₁ := Nat.mul_div_le (u+B).toNat e
  have h₂ := Nat.lt_mul_div_succ (u+B).toNat (NeZero.pos e)
  rw [he] at h₁ h₂
  have h₃ := Nat.mul_div_le (v+B).toNat e
  have h₄ := Nat.lt_mul_div_succ (v+B).toNat (NeZero.pos e)
  rw [mul_add, mul_one] at h₂ h₄
  have h₅ := abs_le.mp hu
  have h₆ := abs_le.mp hv
  apply abs_lt.mpr
  omega

omit [NeZero e] in
lemma digit_le {B : ℕ} {u : ℤ} (hu : |u| ≤ (B:ℤ)) :
    (u+B).toNat / e ≤ 2 * B / e := by
  apply Nat.div_le_div_right
  have := abs_le.mp hu
  omega

lemma large_plane_bound {B : ℕ} (he : e ≤ 4 * B) (n : Triple) :
    (planeCoords e B n).card * e^2 ≤ 216 * B^3 := by
  let code : Triple → Fin 3 → ℕ := fun x i => (x i + B).toNat / e
  let box := Fintype.piFinset fun _ : Fin 3 => range (2*B/e+1)
  have hc : (planeCoords e B n).card ≤ (cyclic e n ×ˢ box).card := by
    apply card_le_card_of_injOn (fun x => (reduce e x,code x))
    · intro x hx
      obtain ⟨hu,hv⟩ := mem_plane.mp hx
      exact mem_product.mpr ⟨hv,Fintype.mem_piFinset.mpr
        (fun i => mem_range.mpr (Nat.lt_succ_of_le (digit_le (hu i))))⟩
    · intro x hx y hy heq
      apply reduce_inj (congrArg Prod.fst heq)
      intro i
      exact digit_width ((mem_plane.mp hx).1 i) ((mem_plane.mp hy).1 i)
        (congrFun (congrArg Prod.snd heq) i)
  rw [card_product, show box.card = (2*B/e+1)^3 by simp [box, Fintype.card_piFinset]] at hc
  have hs : (2*B/e+1)*e ≤ 6*B := by
    rw [add_mul,one_mul, mul_comm _ e]
    have := Nat.mul_div_le (2*B) e
    omega
  calc
    _ ≤ (e * (2*B/e+1)^3) * e^2 := Nat.mul_le_mul_right _
      (hc.trans (Nat.mul_le_mul_right _ (cyclic_card n)))
    _ = ((2*B/e+1)*e)^3 := by ring
    _ ≤ (6*B)^3 := Nat.pow_le_pow_left hs _
    _ = _ := by ring

theorem plane_bound {B : ℕ} (hB : 0 < B) (n : Triple) :
    (planeCoords e B n).card * e^2 ≤ 9*B*e^2 + 216*B^3 := by
  rcases le_total e (4*B) with h | h
  · exact (large_plane_bound h n).trans (Nat.le_add_left _ _)
  · exact (Nat.mul_le_mul_right _ (small_plane_bound hB h n)).trans (Nat.le_add_right _ _)

/-- Project the wedge of (n,e) and (w,c) to its three last-coordinate minors. -/
def wedge3 (e : ℕ) (n w : Triple) (c : ℤ) : Triple := fun i => (e:ℤ) * w i - c * n i

lemma wedge3_mem {n w : Triple} {c : ℤ} {B : ℕ} (h : ∀ i, |wedge3 e n w c i| ≤ (B:ℤ)) :
    wedge3 e n w c ∈ planeCoords e B n := by
  apply mem_plane.mpr
  refine ⟨h,mem_image.mpr ⟨-(c : ZMod e),mem_univ _,?_⟩⟩
  funext i
  simp [wedge3, reduce]

omit [NeZero e] in
/-- The remaining three minors are determined by these coordinates. -/
lemma wedge3_recover (n w : Triple) (c : ℤ) (i j : Fin 3) :
    n i * wedge3 e n w c j - n j * wedge3 e n w c i =
      (e:ℤ) * (n i*w j - n j*w i) := by
  unfold wedge3
  ring


/-- One can use the same count directly on integral exterior coordinates
satisfying the incidence relations with a primitive normal. -/
lemma incidence_mem {n u : Triple} {B : ℕ} (h : ∀ i, |u i| ≤ (B:ℤ))
    (a : Fin 3 → ZMod e) (ha : ∑ i, a i * (n i : ZMod e) = 1)
    (hc : ∀ i j, (e:ℤ) ∣ n i * u j - n j * u i) :
    u ∈ planeCoords e B n := by
  apply mem_plane.mpr
  refine ⟨h,mem_image.mpr ⟨∑ i, a i * (u i : ZMod e),mem_univ _,?_⟩⟩
  funext j
  change (∑ i, a i * (u i : ZMod e)) * (n j : ZMod e) = (u j : ZMod e)
  have hred i : (n i : ZMod e) * (u j : ZMod e) = (n j : ZMod e) * (u i : ZMod e) := by
    rw [← sub_eq_zero, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc i j
  calc
    _ = (∑ i, a i * (n i : ZMod e)) * u j := by
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, mul_comm (u i : ZMod e), ← hred i, mul_assoc]
    _ = _ := by rw [ha,one_mul]

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.plane_bound
#print axioms TwoMarked.Bidegree.incidence_mem
