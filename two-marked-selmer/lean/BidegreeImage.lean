import BidegreeRankTwo

/-!
# The reduction of the image contains the Segre direction

Contracting the tangent congruence by an integral normal n twice
shows that p² divides (n·L)²A for every such normal. No choice of
basis for a saturated lattice is necessary.
-/

namespace TwoMarked.Bidegree

open Finset Matrix

def line (x y : ℤ) : Normal := L x y ∘ slots

lemma line_eq (x y : ℤ) : line x y = ![1,y,x,x*y] := by
  funext i
  fin_cases i
  · change (1:ℤ)*1 = 1; ring
  · change (1:ℤ)*y = y; ring
  · change x*(1:ℤ) = x; ring
  · rfl

def contract (n v : Normal) : ℤ := ∑ i, n i * v i

def Kills (n : Normal) (A : Mat) : Prop := ∀ j, ∑ i, n i * A i j = 0

lemma tangent_normal {n X Y : Normal} {A : Mat} {p a : ℤ}
    (ht : ∀ i j, p^2 ∣ A i j - (a * X i * X j + p * (X i * Y j + Y i * X j)))
    (hn : Kills n A) (j : Fin 4) :
    p^2 ∣ (a * contract n X + p * contract n Y) * X j + p * contract n X * Y j := by
  have hd : p^2 ∣ ∑ i, n i * (A i j - (a * X i * X j + p * (X i * Y j + Y i * X j))) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_right (ht i j) _
  rw [show (∑ i, n i * (A i j - (a * X i * X j + p * (X i * Y j + Y i * X j)))) =
    (∑ i, n i * A i j) - ((a * contract n X + p * contract n Y) * X j +
      p * contract n X * Y j) by
        unfold contract
        rw [add_mul, mul_sum, mul_sum, mul_sum, sum_mul, sum_mul, sum_mul, ← sum_add_distrib,
          ←sum_add_distrib, ←sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring,
    hn, zero_sub, dvd_neg] at hd
  exact hd

lemma tangent_normal_sq {n X Y : Normal} {A : Mat} {p a : ℤ}
    (ht : ∀ i j, p^2 ∣ A i j - (a * X i * X j + p * (X i * Y j + Y i * X j)))
    (hn : Kills n A) (i j : Fin 4) : p^2 ∣ (contract n X)^2 * A i j := by
  have h := tangent_normal ht hn
  have h₂ : p^2 ∣ (a * contract n X + p * contract n Y) * contract n X +
      p * contract n X * contract n Y := by
    rw [show (a * contract n X + p * contract n Y) * contract n X +
      p * contract n X * contract n Y =
      ∑ i, n i * ((a * contract n X + p * contract n Y) * X i + p * contract n X * Y i) by
        let c := a * contract n X + p * contract n Y
        let d := p * contract n X
        change c * (∑ i, n i * X i) + d * (∑ i, n i * Y i) =
          ∑ i, n i * (c * X i + d * Y i)
        rw [mul_sum,mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  obtain ⟨a₀,ha⟩ := h₂
  obtain ⟨b,hb⟩ := h i
  obtain ⟨c,hc⟩ := h j
  obtain ⟨d,hd⟩ := ht i j
  refine ⟨(contract n X)^2 * d + contract n X * (b * X j + c * X i) - a₀ * X i * X j,?_⟩
  linear_combination (contract n X)^2 * hd + contract n X * X j * hb +
    contract n X * X i * hc - X i * X j * ha

lemma mat_inj : Function.Injective mat := by
  intro z v h
  apply matrix_injective
  ext i j
  simpa [mat] using congrArg (fun A => A (slots.symm i) (slots.symm j)) h

lemma mat_bound {p R : ℕ} {x y : ℤ} {z : Form}
    (hz : z ∈ shortDual p x y R) (i j : Fin 4) : |mat z i j| ≤ (R:ℤ) :=
  (mem_dual.mp hz).1 (pairIdx (slots i) (slots j))

theorem line_in_image {p R : ℕ} (hp : p.Prime) (hR : R < p^2)
    {x y : ℤ} {z : Form} (hz : z ∈ shortDual p x y R) (hne : z ≠ 0)
    {n : Normal} (hn : Kills n (mat z)) : (p:ℤ) ∣ contract n (line x y) := by
  obtain ⟨a,b,c,h⟩ := tangent_congruence hz
  by_contra hh
  have hnp := Nat.prime_iff_prime_int.mp hp
  have hnp' : ¬(p:ℤ) ∣ (contract n (line x y))^2 := fun h => hh (hnp.dvd_of_dvd_pow h)
  apply hne
  apply mat_inj
  ext i j
  have hd := tangent_normal_sq (A:=mat z) (p:=(p:ℤ)) (a:=a) (X:=line x y)
    (Y:=M x y b c ∘ slots) (fun k l => h (slots k) (slots l)) hn i j
  have hd' := hnp.pow_dvd_of_dvd_mul_left 2 hnp' hd
  have hb := mat_bound hz i j
  change mat z i j = 0
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd'
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  have := Int.natCast_natAbs (mat z i j)
  omega


def Incident (p : ℕ) (w : Array4) (x y : ℤ) : Prop :=
  ∀ a b i, (p:ℤ) ∣ w a b * line x y i - w i b * line x y a - w a i * line x y b

theorem plane_incident {p R : ℕ} (hp : p.Prime) (hR : R < p^2)
    {x y : ℤ} {z : Form} (hz : z ∈ shortDual p x y R) (hne : z ≠ 0)
    {w : Array4} (hw : Supported w (mat z)) : Incident p w x y := by
  intro a b i
  let n : Normal := fun j =>
    (if j = i then w a b else 0) - (if j = a then w i b else 0) - (if j = b then w a i else 0)
  have hn (v : Normal) : contract n v = w a b * v i - w i b * v a - w a i * v b := by
    simp [contract,n,sub_mul, sum_sub_distrib,ite_mul]
  rw [←hn]
  apply line_in_image hp hR hz hne
  intro j
  change contract n (fun r => mat z r j) = 0
  rw [hn, hw j a b i]
  ring

lemma line_restrict {p : ℕ} {x y : ℤ} {w : Array4} (hw : Skew w)
    (hi : Incident p w x y) :
    (p:ℤ) ∣ w 0 1 * x - w 0 2 * y + w 1 2 ∧
    (p:ℤ) ∣ w 0 1 * (x*y) - w 0 3 * y + w 1 3 ∧
    (p:ℤ) ∣ w 0 2 * (x*y) - w 0 3 * x + w 2 3 := by
  have f (i j : Fin 4) : (p:ℤ) ∣
      w 0 i * line x y j - w 0 j * line x y i + w i j := by
    have h := hi 0 i j
    rw [hw j i,line_eq] at h
    rw [line_eq]
    simpa [sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using h
  simpa [line_eq] using And.intro (f 1 2) (And.intro (f 1 3) (f 2 3))

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.line_in_image
#print axioms TwoMarked.Bidegree.plane_incident
