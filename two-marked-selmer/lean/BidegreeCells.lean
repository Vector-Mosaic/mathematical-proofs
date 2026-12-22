import BidegreeSpacing

/-!
# Integral cells for the kernel of a single linear equation

Drop the coordinate of largest coefficient. Equality of the remaining
digits then controls every coordinate. This gives two-dimensional
packing for planes and five-dimensional packing for hyperplanes.
-/

namespace TwoMarked.Bidegree

open Finset

variable {d T R : ℕ}

def digitBox (d R T : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d => range (2*R/(T+1)+1)

lemma digitBox_card : (digitBox d R T).card = (2*R/(T+1)+1)^d := by
  simp [digitBox, Fintype.card_piFinset]

def digits (R T : ℕ) (i : Fin (d+1)) (u : Fin (d+1) → ℤ) : Fin d → ℕ :=
  fun j => (u (i.succAbove j) + R).toNat / (T+1)

lemma digits_mem (i : Fin (d+1)) {u : Fin (d+1) → ℤ} (h : ∀ j, |u j| ≤ (R:ℤ)) :
    digits R T i u ∈ digitBox d R T :=
  Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (Nat.lt_succ_of_le (digit_le (h _)))

def large {ι : Type} (n : ι → ℤ) (i : ι) : Prop :=
  n i ≠ 0 ∧ ∀ j, |n j| ≤ |n i|

lemma exists_large {ι : Type} [Fintype ι] {n : ι → ℤ} (h : ∃ i, n i ≠ 0) :
    ∃ i, large n i := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |n j|) ⟨r,mem_univ _⟩
  exact ⟨i, abs_pos.mp ((abs_pos.mpr hr).trans_le (hi r (mem_univ _))),
    fun j => hi j (mem_univ _)⟩

lemma omitted_bound (hd : 0 < d) {n u : Fin (d+1) → ℤ} {i : Fin (d+1)}
    (hi : large n i) (he : ∑ j, n j * u j = 0)
    (h : ∀ j, |u (i.succAbove j)| ≤ (T:ℤ)) (k : Fin (d+1)) :
    |u k| ≤ ((d*T:ℕ):ℤ) := by
  by_cases hk : k = i
  · subst k
    rw [Fin.sum_univ_succAbove _ i] at he
    have h₁ : n i*u i = -∑ j, n (i.succAbove j)*u (i.succAbove j) := eq_neg_of_add_eq_zero_left he
    apply Int.le_of_mul_le_mul_left _ (abs_pos.mpr hi.1)
    rw [←abs_mul,h₁,abs_neg]
    calc
      _ ≤ ∑ j, |n (i.succAbove j)*u (i.succAbove j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, |n i| *(T:ℤ) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hi.2 _) (h j) (abs_nonneg _) (abs_nonneg _)
      _ = _ := by simp; ring
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
    exact (h j).trans (by exact_mod_cast Nat.le_mul_of_pos_left T hd)

lemma digits_close (hd : 0 < d) {n u v : Fin (d+1) → ℤ} {i : Fin (d+1)}
    (hi : large n i) (hu : ∑ j, n j * u j = 0) (hv : ∑ j, n j * v j = 0)
    (h₁ : ∀ j, |u j| ≤ (R:ℤ)) (h₂ : ∀ j, |v j| ≤ (R:ℤ))
    (he : digits R T i u = digits R T i v) (k : Fin (d+1)) :
    |u k - v k| ≤ ((d*T:ℕ):ℤ) := by
  refine omitted_bound hd (u:=fun j => u j - v j) hi ?_ ?_ k
  · simp [mul_sub,sum_sub_distrib,hu,hv]
  · intro j
    have h := digit_width (e:=T+1) (h₁ (i.succAbove j)) (h₂ (i.succAbove j)) (congrFun he j)
    omega


lemma cell_count (d : ℕ) {c K : ℕ} (h : K ≤ c*(T+1)) (hR : K ≤ 2*R) :
    (digitBox d R T).card * K^d ≤ ((2*c+2)*R)^d := by
  rw [digitBox_card, ←mul_pow]
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul]
  have hm := Nat.mul_le_mul_left (2*R/(T+1)) h
  have hn := Nat.mul_le_mul_left c (Nat.div_mul_le_self (2*R) (T+1))
  nlinarith

variable {p B : ℕ} {w : Array4} {a b : Fin 4} {x y : ℤ}

lemma pivot_limit (hp : p.Prime) (hx : Balanced p x) (hy : Balanced p y)
    (hR : R ≤ dualRadius p) {z : Form} (hz : z ∈ shortDual p x y R) (hne : z ≠ 0)
    (hw : Skew w) (hg : primPlane w) (hs : Supported w (mat z))
    (hpiv : w a b ≠ 0) : p * (w a b).natAbs ≤ 2 * R := by
  have h₀ := dual_mono hz (hR.trans (by omega : dualRadius p ≤ 2*dualRadius p))
  have h := (pivot_large hp hx hy h₀ hne hw hs hg (a,b) hpiv).trans
    (pivot_upper (block_bound hz a b))
  change (p:ℤ)^2 * (w a b)^2 ≤ _ at h
  have h₁ : ((p:ℤ) * |w a b|)^2 ≤ 2*(R:ℤ)^2 := by rw [mul_pow,sq_abs]; exact h
  have h₂ : (p:ℤ) * |w a b| ≤ 2*(R:ℤ) := by nlinarith [sq_nonneg (R:ℤ)]
  rw [← Int.natCast_natAbs] at h₂
  exact_mod_cast h₂

lemma pivot_small (hp : p.Prime) (hR : R ≤ dualRadius p)
    (h : p * B ≤ 2 * R) : 4*B^2 < p := by
  have hs : 1000 * dualRadius p ≤ p * (p.sqrt + 1) := Nat.mul_div_le _ _
  have h₁ : 500*B ≤ p.sqrt+1 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    nlinarith
  have hh := Nat.sqrt_le p
  have h₂ : p.sqrt ≤ p := by nlinarith
  nlinarith [Nat.pow_le_pow_left h₁ 2,hp.pos]

theorem plane_chart_count (hp : p.Prime) (hx : Balanced p x) (hy : Balanced p y)
    (hR : R ≤ dualRadius p) (hw : planeSize w B) (hg : primPlane w)
    (hpiv : w a b ≠ 0) (hB : (w a b).natAbs = B)
    (S : Finset Form) (hS : ∀ z ∈ S,
      z ∈ shortDual p x y R ∧ z ≠ 0 ∧ Supported w (mat z)) :
    S.card * (p*B)^2 ≤ 100*R^2 := by
  by_cases ht : S.Nonempty
  · obtain ⟨z,hz⟩ := ht
    obtain ⟨hz',hne,hs⟩ := hS z hz
    have hlim := pivot_limit hp hx hy hR hz' hne hw.1 hg hs hpiv
    rw [hB] at hlim
    have hsmall := pivot_small hp hR hlim
    have hi := plane_incident hp (hR.trans_lt (by have := radius_small hp.pos; omega)) hz' hne hs
    obtain ⟨h₁,h₂⟩ := quadratics_nonzero hp hsmall hx hy hw hi
    obtain ⟨j,hj⟩ := exists_large (planeCut_nonzero hw h₁ h₂ hpiv)
    let D := p*B/4
    let code := fun v => digits R D j (block (mat v) a b)
    have hm : Set.MapsTo code ↑S ↑(digitBox 2 R D) :=
      fun v hv => digits_mem j (block_bound (hS v hv).1 a b)
    have hi : Set.InjOn code ↑S := by
      intro v hv t ht he
      obtain ⟨hv',_,hs₁⟩ := hS v hv
      obtain ⟨ht',_,hs₂⟩ := hS t ht
      have hd := digits_close (by decide : 0 < 2) hj (supported_cut hs₁ a b) (supported_cut hs₂ a b)
        (block_bound hv' a b) (block_bound ht' a b) (show digits R D j _ = digits R D j _ from he)
      apply plane_separation hp hx hy hR hv' ht' hw.1 hg hs₁ hs₂ a b hpiv (2*D) hd
      have hpos : 0 < p*B := Nat.mul_pos hp.pos (by rw [←hB]; exact Int.natAbs_pos.mpr hpiv)
      have hlt : 2*(2*D)^2 < (p*B)^2 := by
        have h₀ : 4*D ≤ p*B := Nat.mul_div_le _ _
        nlinarith [Nat.pow_le_pow_left h₀ 2]
      rw [← sq_abs (w a b), ← Int.natCast_natAbs,hB,←mul_pow]
      exact_mod_cast hlt
    have hcard := Nat.mul_le_mul_right ((p*B)^2) (card_le_card_of_injOn code hm hi)
    refine hcard.trans ((cell_count 2 (c:=4) (by unfold D; omega) hlim).trans ?_)
    exact le_of_eq (by ring)
  · simp [not_nonempty_iff_eq_empty.mp ht]

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.plane_chart_count
