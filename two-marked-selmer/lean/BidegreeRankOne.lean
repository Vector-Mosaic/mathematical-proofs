import BidegreeMinors

/-!
# Small rank-one matrices are impossible on balanced flags

The primitive direction of a putative rank-one matrix must reduce to
the Segre point.  Its two factors would have lifts which are too short.
-/

namespace TwoMarked.Bidegree

open Finset Matrix

variable {ι κ : Type} [Fintype ι]

lemma primitive_part (v : ι → ℤ) {s : ι} (hs : v s ≠ 0) :
    ∃ d : ℤ, ∃ u : ι → ℤ, d ≠ 0 ∧ (∀ i, v i = d * u i) ∧ univ.gcd u = 1 := by
  let d := univ.gcd v
  have hd : d ≠ 0 := fun h => hs ((gcd_eq_zero_iff.mp h) s (mem_univ _))
  have h : ∀ i, d ∣ v i := fun i => gcd_dvd (mem_univ i)
  choose u hu using h
  refine ⟨d,u,hd,hu,?_⟩
  have he : d = univ.gcd (fun i => d * u i) := congrArg (fun f => univ.gcd f) (funext hu)
  have hn : normalize d = d := normalize_gcd
  rw [Finset.gcd_mul_left, hn] at he
  exact mul_left_cancel₀ hd (by rw [mul_one]; exact he.symm)

/-- A rational multiple of a primitive integral vector, when integral,
is already its integral multiple. -/
lemma primitive_multiple {u v : ι → ℤ} (hu : univ.gcd u = 1)
    {s : ι} (hs : u s ≠ 0) (h : ∀ i, u s * v i = v s * u i) :
    ∃ c : ℤ, ∀ i, v i = c * u i := by
  have hd : u s ∣ univ.gcd (fun i => v s * u i) :=
    dvd_gcd (fun i _ => by rw [← h]; exact dvd_mul_right _ _)
  rw [Finset.gcd_mul_left, hu, mul_one, dvd_normalize_iff] at hd
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,fun i => mul_left_cancel₀ hs (by rw [h, hc]; ring)⟩

lemma rankOne_decompose (A : ι → κ → ℤ) {s : ι} {t : κ} (hne : A s t ≠ 0)
    (h : ∀ i j, A s t * A i j = A i t * A s j) :
    ∃ u : ι → ℤ, ∃ v : κ → ℤ, u s ≠ 0 ∧ univ.gcd u = 1 ∧
      ∀ i j, A i j = u i * v j := by
  obtain ⟨d,u,hd,hu,hg⟩ := primitive_part (fun i => A i t) hne
  have hs : u s ≠ 0 := fun he => hne (by rw [hu, he, mul_zero])
  have hcol (j : κ) : ∃ c : ℤ, ∀ i, A i j = c * u i := by
    apply primitive_multiple (v := fun i => A i j) hg hs
    intro i
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, ← hu, h, hu i]
    ring
  choose v hv using hcol
  exact ⟨u,v,hs,hg,fun i j => by rw [hv j i, mul_comm]⟩

lemma symmetric_decompose {A : Matrix ι ι ℤ} (hsymm : A.IsSymm) {s t : ι} (hne : A s t ≠ 0)
    (h : ∀ i j, A s t * A i j = A i t * A s j) :
    ∃ u : ι → ℤ, ∃ k : ℤ, k ≠ 0 ∧ univ.gcd u = 1 ∧
      ∀ i j, A i j = k * u i * u j := by
  obtain ⟨u,v,hs,hg,hA⟩ := rankOne_decompose (fun i j => A i j) hne h
  have hcol : ∀ i, u s * v i = v s * u i := by
    intro i
    rw [← hA, mul_comm (v s), ← hA]
    exact hsymm.apply i s
  obtain ⟨k,hk⟩ := primitive_multiple hg hs hcol
  have h' (i j) : A i j = k * u i * u j := by rw [hA, hk]; ring
  exact ⟨u,k,fun he => hne (by rw [h', he]; ring),hg,h'⟩


/-- We only need length ≥ p^(3/8) for these two exclusions. -/
def Balanced (p : ℕ) (x : ℤ) : Prop :=
  ∀ r s : ℤ, ¬(p:ℤ) ∣ r → (p:ℤ) ∣ s - x*r →
    (p:ℤ)^3 ≤ (r^2+s^2)^4

lemma segre_decompose (v : Slot → ℤ) (hv : v (0,0) ≠ 0)
    (h : v (0,0) * v (1,1) = v (0,1) * v (1,0)) :
    ∃ u w : Fin 2 → ℤ, ∀ i j, v (i,j) = u i * w j := by
  have hh : ∀ i j : Fin 2, v (0,0) * v (i,j) = v (i,0) * v (0,j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, mul_comm]
    ring
  obtain ⟨u,w,_,_,hw⟩ := rankOne_decompose (fun i j => v (i,j)) hv hh
  exact ⟨u,w,hw⟩

lemma radius_small {p : ℕ} (hp : 0 < p) : 2 * dualRadius p < p^2 := by
  have h : 1000 * dualRadius p ≤ p * (p.sqrt+1) := Nat.mul_div_le _ _
  have hs : p.sqrt ≤ p := by nlinarith [Nat.sqrt_le p]
  nlinarith

lemma direction_of_rankOne {p : ℕ} (hp : p.Prime) {x y : ℤ} {z : Form}
    (hz : z ∈ shortDual p x y (2 * dualRadius p))
    (v : Slot → ℤ) (k : ℤ) (hk : k ≠ 0) (hg : univ.gcd v = 1)
    (hA : ∀ i j, asMatrix z i j = k * v i * v j) :
    (¬(p:ℤ) ∣ v (0,0)) ∧ ∀ i, (p:ℤ) ∣ v i - L x y i * v (0,0) := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hnon : ¬(p:ℤ)^2 ∣ k := by
    intro hd
    have hv : ∃ i, v i ≠ 0 := by
      by_contra! h
      have h0 : univ.gcd v = 0 := gcd_eq_zero_iff.mpr (fun i _ => h i)
      omega
    obtain ⟨i,hi⟩ := hv
    have bound : |asMatrix z i i| < (p:ℤ)^2 := by
      apply lt_of_le_of_lt ((mem_dual.mp hz).1 (pairIdx i i))
      exact_mod_cast radius_small hp.pos
    have he : asMatrix z i i = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (show (p:ℤ)^2 ∣ asMatrix z i i by rw [hA]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
      have h := abs_lt.mp bound
      omega
    rw [hA] at he
    exact mul_ne_zero (mul_ne_zero hk hi) hi he
  obtain ⟨a,b,c,h⟩ := tangent_congruence hz
  have hL : L x y (0,0) = 1 := by simp [L,binary]
  have hM : M x y b c (0,0) = 0 := by simp [M,tangent,binary]
  have hc (i : Slot) : (p:ℤ) ∣ v i - L x y i * v (0,0) := by
    have hh : (p:ℤ)^2 ∣ k * (v i - L x y i * v (0,0))^2 := by
      obtain ⟨w₁,h₁⟩ := h i i
      obtain ⟨w₂,h₂⟩ := h i (0,0)
      obtain ⟨w₃,h₃⟩ := h (0,0) (0,0)
      simp only [hA, hL, hM] at h₁ h₂ h₃
      refine ⟨w₁ - 2 * L x y i * w₂ + (L x y i)^2 * w₃, ?_⟩
      linear_combination h₁ - 2 * L x y i * h₂ + (L x y i)^2 * h₃
    by_contra hnv
    exact hnon (hp'.pow_dvd_of_dvd_mul_right 2
      (fun hh' => hnv (hp'.dvd_of_dvd_pow hh')) hh)
  refine ⟨?_,hc⟩
  intro hd
  apply hp'.not_dvd_one
  rw [← hg]
  apply Finset.dvd_gcd
  intro i _
  simpa using dvd_add (hc i) (dvd_mul_of_dvd_right hd (L x y i))


lemma large_rankOne {p : ℕ} (hp : p.Prime) {x y : ℤ} (hx : Balanced p x) (hy : Balanced p y)
    {v : Slot → ℤ} (hv : ¬(p:ℤ) ∣ v (0,0))
    (hc : ∀ i, (p:ℤ) ∣ v i - L x y i * v (0,0))
    (h : v (0,0) * v (1,1) = v (0,1) * v (1,0)) :
    (p:ℤ)^6 ≤ (v (0,0)^2 + v (0,1)^2 + v (1,0)^2 + v (1,1)^2)^4 := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨u,w,hw⟩ := segre_decompose v (by intro he; rw [he] at hv; exact hv (dvd_zero _)) h
  rw [hw] at hv
  have h₁ : ¬(p:ℤ) ∣ u 0 := fun h => hv (dvd_mul_of_dvd_left h _)
  have h₂ : ¬(p:ℤ) ∣ w 0 := fun h => hv (dvd_mul_of_dvd_right h _)
  have hu := hx _ (u 1) h₁ (by
    have he := hc (1,0)
    rw [hw, hw, show L x y (1,0) = x by simp [L,binary]] at he
    apply (hp'.dvd_or_dvd (a:=u 1 - x * u 0) (b:=w 0) ?_).resolve_right h₂
    convert he using 1
    ring)
  have hw' := hy _ (w 1) h₂ (by
    have he := hc (0,1)
    rw [hw, hw, show L x y (0,1) = y by simp [L,binary]] at he
    apply (hp'.dvd_or_dvd (a:=w 1 - y * w 0) (b:=u 0) ?_).resolve_right h₁
    convert he using 1
    ring)
  have hh := mul_le_mul hu hw' (by positivity) (by positivity)
  rw [hw,hw,hw,hw]
  convert hh using 1 <;> ring

lemma matrix_injective : Function.Injective asMatrix := by
  have hidx : ∀ i : Coord, ∃ j k, pairIdx j k = i := by decide
  intro a b he
  funext i
  obtain ⟨j,k,rfl⟩ := hidx i
  exact congrArg (fun A => A j k) he

/-- Every nonzero short dual vector, also at twice the dual radius,
has a matrix of rank at least two. -/
theorem exists_nonzero_minor {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : Balanced p x) (hy : Balanced p y) {z : Form}
    (hz : z ∈ shortDual p x y (2 * dualRadius p)) (hne : z ≠ 0) :
    ∃ i j k l, asMatrix z i j * asMatrix z k l ≠ asMatrix z k j * asMatrix z i l := by
  have hA : ∃ i j, asMatrix z i j ≠ 0 := by
    by_contra! h
    exact hne (matrix_injective (by ext i j; exact h i j))
  obtain ⟨i,j,hij⟩ := hA
  by_contra! hn
  obtain ⟨v,k,hk,hg,he⟩ := symmetric_decompose (symmetric z) hij (hn i j)
  obtain ⟨hv,hc⟩ := direction_of_rankOne hp hz v k hk hg he
  have hq := trace_eq z
  rw [he,he,mul_assoc,mul_assoc] at hq
  have h₀ := large_rankOne hp hx hy hv hc (mul_left_cancel₀ hk hq)
  have ht (s : Slot) : v s^2 ≤ 2 * (dualRadius p:ℤ) := by
    have hh : |asMatrix z s s| ≤ ((2*dualRadius p : ℕ):ℤ) := (mem_dual.mp hz).1 (pairIdx s s)
    rw [he, mul_assoc, ← pow_two, abs_mul, abs_of_nonneg (sq_nonneg (v s))] at hh
    push_cast at hh
    nlinarith [mul_le_mul_of_nonneg_right (Int.one_le_abs hk) (sq_nonneg (v s))]
  have hall : v (0,0)^2 + v (0,1)^2 + v (1,0)^2 + v (1,1)^2 ≤
      8 * (dualRadius p:ℤ) := by linarith [ht (0,0), ht (0,1), ht (1,0), ht (1,1)]
  have hh := h₀.trans (pow_le_pow_left₀ (by positivity) hall 4)
  have hr : 10000 * (dualRadius p:ℤ)^4 < (p:ℤ)^6 := by exact_mod_cast radius_fourth hp.pos
  linarith [show 0 ≤ (dualRadius p:ℤ)^4 by positivity]

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.exists_nonzero_minor
