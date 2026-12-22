import Dual
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Direct box transference for congruence lattices

The finite-index term and the lower-scale term are alternatives.  If all
cosets meet the large box, translate by representatives of the quotient.
Otherwise a shortest representative of an omitted coset gives a path of
well-separated translates.  This proof uses integer coordinates only up to
the conversion of the radii to reals.  It needs no Fourier estimates.
-/

namespace TwoMarked.Transference

open Finset
open scoped Classical

variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℤ

/-- Integer points in the closed box with sup radius n. -/
def cube (d n : ℕ) : Finset (Vec d) :=
  Fintype.piFinset (fun _ => Icc (-(n : ℤ)) n)

/-- A one-sided box.  Differences lie in the closed box of the same radius. -/
def octant (d n : ℕ) : Finset (Vec d) :=
  Fintype.piFinset (fun _ => Icc (0 : ℤ) n)

theorem mem_cube {n : ℕ} {x : Vec d} :
    x ∈ cube d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [cube, Fintype.mem_piFinset, mem_Icc]

theorem mem_octant {n : ℕ} {x : Vec d} :
    x ∈ octant d n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ n := by
  simp only [octant, Fintype.mem_piFinset, mem_Icc]

@[simp]
theorem card_cube (d n : ℕ) : (cube d n).card = (2 * n + 1)^d := by
  have e : ((n : ℤ) + 1 + ↑n).toNat = 2 * n + 1 := by omega
  simp [cube, Fintype.card_piFinset, Int.card_Icc, e]

@[simp]
theorem card_octant (d n : ℕ) : (octant d n).card = (n + 1)^d := by
  simp [octant, Fintype.card_piFinset, Int.card_Icc]

noncomputable def points (L : AddSubgroup (Vec d)) (n : ℕ) : Finset (Vec d) :=
  (cube d n).filter (· ∈ L)

@[simp]
theorem mem_points {L : AddSubgroup (Vec d)} {n : ℕ} {x : Vec d} :
    x ∈ points L n ↔ x ∈ cube d n ∧ x ∈ L := by
  simp [points]

/-- If each coset has a representative in the box then translating the
lattice points by those representatives fills disjoint subsets of twice
the box. -/
theorem covering (L : AddSubgroup (Vec d)) [L.FiniteIndex] {U : ℕ}
    (h : ∀ v : Vec d, ∃ w ∈ cube d U, v - w ∈ L) :
    L.index * (points L U).card ≤ (4 * U + 1)^d := by
  let _ := Fintype.ofFinite (Vec d ⧸ L)
  have ex : ∀ q : Vec d ⧸ L, ∃ w ∈ cube d U, (w : Vec d ⧸ L) = q := by
    intro q
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨w, hw, he⟩ := h v
    exact ⟨w, hw, (QuotientAddGroup.eq_iff_sub_mem.mpr he).symm⟩
  choose rep hrep hq using ex
  have hir : ((univ : Finset (Vec d ⧸ L)) ×ˢ points L U).card ≤ (cube d (2*U)).card := by
    apply card_le_card_of_injOn (fun a => rep a.1 + a.2)
    · rintro ⟨u,x⟩ hx
      have hh := (mem_points.mp (mem_product.mp hx).2).1
      apply mem_cube.mpr
      intro i
      have hu := mem_cube.mp (hrep u) i
      have hv := mem_cube.mp hh i
      change -(↑(2 * U) : ℤ) ≤ rep u i + x i ∧ rep u i + x i ≤ ↑(2 * U)
      change -(U : ℤ) ≤ x i ∧ x i ≤ U at hv
      omega
    · rintro ⟨u,x⟩ hx ⟨v,y⟩ hy he
      change rep u + x = rep v + y at he
      have hxl : x ∈ L := (mem_points.mp (mem_product.mp hx).2).2
      have hyl : y ∈ L := (mem_points.mp (mem_product.mp hy).2).2
      have e : u = v := by
        rw [← hq u, ← hq v, QuotientAddGroup.eq_iff_sub_mem]
        rw [show rep u - rep v = y - x by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]]
        exact L.sub_mem hyl hxl
      subst v
      exact Prod.ext rfl (add_left_cancel he)
  rw [card_product, card_univ, ← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card,
    card_cube, show 2*(2*U)+1 = 4*U+1 by omega] at hir
  exact hir

/-- Truncation in each coordinate puts an intermediate point on a shortest
path in the sup metric. -/
def clip (w : Vec d) (t : ℕ) : Vec d :=
  fun i => max (-(t : ℤ)) (min (t : ℤ) (w i))

theorem clip_mem (w : Vec d) (t : ℕ) : clip w t ∈ cube d t := by
  apply mem_cube.mpr
  intro i
  unfold clip
  omega

theorem clip_diff {w : Vec d} {D t : ℕ} (hw : w ∈ cube d D) (ht : t ≤ D) :
    w - clip w t ∈ cube d (D-t) := by
  apply mem_cube.mpr
  intro i
  have hi := mem_cube.mp hw i
  simp only [Pi.sub_apply, clip]
  omega

/-- Obtain a shortest representative of an omitted coset. -/
theorem omitted (L : AddSubgroup (Vec d)) {U : ℕ}
    (h : ¬ ∀ v : Vec d, ∃ w ∈ cube d U, v - w ∈ L) :
    ∃ D > U, ∃ w ∈ cube d D,
      ∀ n : ℕ, ∀ x ∈ cube d n, w - x ∈ L → D ≤ n := by
  push Not at h
  obtain ⟨v, hv⟩ := h
  have ex : ∃ n : ℕ, ∃ x ∈ cube d n, v - x ∈ L := by
    refine ⟨univ.sup (fun i => (v i).natAbs), v, mem_cube.mpr ?_, by simp⟩
    intro i
    have hh := le_sup (f := fun j => (v j).natAbs) (mem_univ i)
    omega
  let D := Nat.find ex
  obtain ⟨w, hw, hl⟩ := Nat.find_spec ex
  have hu : D > U := by
    by_contra! hle
    refine hv w (mem_cube.mpr ?_) hl
    intro i
    have hh := mem_cube.mp hw i
    change Nat.find ex ≤ U at hle
    omega
  refine ⟨D, hu, w, hw, ?_⟩
  intro n x hx e
  exact Nat.find_min' ex ⟨x, hx, by simpa using L.add_mem hl e⟩

/-- Truncating a minimal representative to radius t gives a whole family
of shorter minimal representatives.  If two such translates meet modulo
the lattice after perturbation by the one-sided r-box, then t ≤ s + r. -/
theorem clip_bound (L : AddSubgroup (Vec d)) {D t s r : ℕ} {w y z : Vec d}
    (hw : w ∈ cube d D)
    (hmin : ∀ n : ℕ, ∀ x ∈ cube d n, w - x ∈ L → D ≤ n)
    (ht : t ≤ D)
    (hy : y ∈ octant d r) (hz : z ∈ octant d r)
    (he : (clip w t + y) - (clip w s + z) ∈ L) :
    t ≤ s + r := by
  have hu : w - ((clip w t + y) - (clip w s + z)) ∈ cube d (D - t + s + r) := by
    apply mem_cube.mpr
    intro i
    have hv := mem_cube.mp (clip_diff hw ht) i
    have hs := mem_cube.mp (clip_mem w s) i
    have hy' := mem_octant.mp hy i
    have hz' := mem_octant.mp hz i
    simp only [Pi.sub_apply, Pi.add_apply] at hv ⊢
    omega
  have hh := hmin _ _ hu (by rw [sub_sub_cancel]; exact he)
  omega

/-- In the noncovering case we obtain m mutually separated translates
inside the original box. -/
theorem separated (L : AddSubgroup (Vec d)) {m U r : ℕ}
    (h : ¬ ∀ v : Vec d, ∃ w ∈ cube d U, v - w ∈ L)
    (hsize : m * (r+1) ≤ U) :
    ∃ z : ℕ → Vec d, (∀ i < m, z i ∈ cube d U) ∧
      ∀ i < m, ∀ j < m, ∀ y ∈ octant d r, ∀ v ∈ octant d r,
        (z i + y) - (z j + v) ∈ L → i = j := by
  obtain ⟨D,hD,w,hw,hmin⟩ := omitted L h
  have ht (i : ℕ) (hi : i < m) : i * (r+1) ≤ U :=
    (Nat.mul_le_mul_right _ hi.le).trans hsize
  refine ⟨fun i => clip w (i * (r+1)), ?_, ?_⟩
  · intro i hi
    apply mem_cube.mpr
    intro k
    have hh := mem_cube.mp (clip_mem w (i*(r+1))) k
    have hb := ht i hi
    dsimp only
    omega
  · intro i hi j hj y hy v hv he
    have h₁ := clip_bound L hw hmin ((ht i hi).trans hD.le) hy hv he
    have h₂ := clip_bound L hw hmin ((ht j hj).trans hD.le) hv hy
      (by simpa only [neg_sub] using L.neg_mem he)
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hh := Nat.mul_le_mul_right (r+1) hlt
      rw [Nat.succ_mul] at hh
      omega
    · exact heq
    · have hh := Nat.mul_le_mul_right (r+1) hgt
      rw [Nat.succ_mul] at hh
      omega

/-- In the noncovering case map (x,i,y) to x + (zᵢ + y).  Once the
output is fixed the index i is determined.  Differences of the x's
are lattice points of radius at most r. -/
theorem packing {L A : AddSubgroup (Vec d)} (ha : L ≤ A) {m U r : ℕ}
    (h : ¬ ∀ v : Vec d, ∃ w ∈ cube d U, v - w ∈ L)
    (hsize : m * (r+1) ≤ U) (hr : r ≤ U) :
    (points L U).card * (m * (r + 1)^d) ≤ (points A r).card * (6 * U + 1)^d := by
  obtain ⟨z,hz,hsep⟩ := separated L h hsize
  let B := points L U ×ˢ (range m ×ˢ octant d r)
  let F : Vec d × ℕ × Vec d → Vec d := fun a => a.1 + (z a.2.1 + a.2.2)
  have hb (x : Vec d) (i : ℕ) (y : Vec d) (hx : (x,i,y) ∈ B) :
      (x ∈ cube d U ∧ x ∈ L) ∧ i < m ∧ y ∈ octant d r := by
    simpa only [B, mem_product, mem_points, mem_range] using hx
  have hmap : ∀ a ∈ B, F a ∈ cube d (3*U) := by
    rintro ⟨x,i,y⟩ hmem
    obtain ⟨⟨hx,_⟩,hi,hy⟩ := hb x i y hmem
    apply mem_cube.mpr
    intro k
    have hh := mem_cube.mp hx k
    have hh' := mem_cube.mp (hz i hi) k
    have hh'' := mem_octant.mp hy k
    simp only [F, Pi.add_apply]
    omega
  have heq (x x' : Vec d) (i j : ℕ) (y v : Vec d)
      (h₁ : (x,i,y) ∈ B) (h₂ : (x',j,v) ∈ B) (he : F (x,i,y) = F (x',j,v)) :
      i = j ∧ x - x' = v - y := by
    obtain ⟨⟨_,hxl⟩,hi,hy⟩ := hb x i y h₁
    obtain ⟨⟨_,hxl'⟩,hj,hv⟩ := hb x' j v h₂
    change x + (z i + y) = x' + (z j + v) at he
    have hrw : (z i + y) - (z j + v) = x' - x := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ x]
      exact he
    have hij := hsep i hi j hj y hy v hv (hrw.symm ▸ L.sub_mem hxl' hxl)
    subst j
    rw [add_sub_add_left_eq_sub] at hrw
    exact ⟨rfl, by simpa only [neg_sub] using congrArg Neg.neg hrw.symm⟩
  have hf : ∀ b ∈ cube d (3*U), (B.filter fun a => F a = b).card ≤ (points A r).card := by
    intro b _
    by_cases hn : (B.filter fun a => F a = b).Nonempty
    · obtain ⟨⟨x',j,v⟩,ht⟩ := hn
      obtain ⟨htB,htF⟩ := mem_filter.mp ht
      obtain ⟨⟨_,hx'⟩,_,hv⟩ := hb x' j v htB
      apply card_le_card_of_injOn (fun a => a.1 - x')
      · rintro ⟨x,i,y⟩ hx
        obtain ⟨hxB,hxF⟩ := mem_filter.mp hx
        obtain ⟨⟨_,hxl⟩,_,hy⟩ := hb x i y hxB
        have hxy := (heq x x' i j y v hxB htB (hxF.trans htF.symm)).2
        refine mem_points.mpr ⟨?_, ha (L.sub_mem hxl hx')⟩
        change x - x' ∈ cube d r
        rw [hxy]
        apply mem_cube.mpr
        intro k
        have hy' := mem_octant.mp hy k
        have hv' := mem_octant.mp hv k
        rw [Pi.sub_apply]
        omega
      · rintro ⟨x₁,i₁,y₁⟩ h₁ ⟨x₂,i₂,y₂⟩ h₂ e
        obtain ⟨h₁B,h₁F⟩ := mem_filter.mp h₁
        obtain ⟨h₂B,h₂F⟩ := mem_filter.mp h₂
        have hx : x₁ = x₂ := sub_left_inj.mp e
        obtain ⟨hi,hy⟩ := heq x₁ x₂ i₁ i₂ y₁ y₂ h₁B h₂B (h₁F.trans h₂F.symm)
        rw [hx, sub_self, eq_comm, sub_eq_zero] at hy
        rw [hx, hi, hy]
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _
  have hh := card_le_mul_card_image_of_maps_to hmap _ hf
  simpa only [B, card_product, card_range, card_octant, card_cube,
    show 2*(3*U)+1 = 6*U+1 by omega] using hh

/-- The number N(L,s) of integer lattice points of sup norm at most s,
for a nonnegative real radius. -/
noncomputable def N (L : AddSubgroup (Vec d)) (s : ℝ) : ℕ :=
  (points L ⌊s⌋₊).card

theorem mem_real_box {x : Vec d} {L : AddSubgroup (Vec d)} {s : ℝ} (hs : 0 ≤ s) :
    x ∈ points L ⌊s⌋₊ ↔ (∀ i, |(x i : ℝ)| ≤ s) ∧ x ∈ L := by
  rw [mem_points, mem_cube]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.le_floor_iff hs]
  omega

/-- Determinant-normalized estimate. Only the index of L is needed,
with no restriction on the index of A. Here p need not be prime. -/
theorem pointwise {L A : AddSubgroup (Vec d)} (ha : L ≤ A)
    {p m : ℕ} (hp : 0 < p) (hi : L.index = p^6) (hm : m ≤ p)
    {U r : ℝ} (hU : 1 ≤ U) (hr : 1 ≤ r) (hs : 2 * m * r ≤ U) :
    m * ((N L U : ℝ) / U^d) ≤
      (7 : ℝ)^d * (1 / (p : ℝ)^5 + (N A r : ℝ) / r^d) := by
  have hU' : 0 < U := by linarith
  have hr' : 0 < r := by linarith
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  by_cases hm' : m = 0
  · subst m
    rw [Nat.cast_zero, zero_mul]
    positivity
  have hmr : (m : ℝ) ≥ 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm'
  have hfu := Nat.floor_le hU'.le
  have hfr := Nat.floor_le hr'.le
  have hru : r ≤ U := by nlinarith
  have hs' : m * (⌊r⌋₊ + 1) ≤ ⌊U⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith
  by_cases hc : ∀ v : Vec d, ∃ w ∈ cube d ⌊U⌋₊, v - w ∈ L
  · have : L.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by rw [hi]; positivity)
    have hcount : (p : ℝ)^6 * N L U ≤ (4 * (⌊U⌋₊ : ℝ) + 1)^d := by
      have hc' := covering L hc
      rw [hi] at hc'
      unfold N
      exact_mod_cast hc'
    have hu : 4 * (⌊U⌋₊ : ℝ) + 1 ≤ 7 * U := by linarith
    have hcount' := hcount.trans (pow_le_pow_left₀ (by positivity) hu d)
    rw [mul_pow] at hcount'
    calc
      _ ≤ (p : ℝ) * ((N L U : ℝ) / U^d) := by gcongr
      _ ≤ (7 : ℝ)^d * (1 / (p : ℝ)^5) := by
        field_simp
        linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hcount : (N L U : ℝ) * (m * ((⌊r⌋₊ : ℝ) + 1)^d) ≤
        N A r * (6 * (⌊U⌋₊ : ℝ) + 1)^d := by
      unfold N
      exact_mod_cast packing ha hc hs' (Nat.floor_mono hru)
    have hu : 6 * (⌊U⌋₊ : ℝ) + 1 ≤ 7 * U := by linarith
    have hcount' : (N L U : ℝ) * (m * r^d) ≤ N A r * (7 * U)^d := by
      refine le_trans ?_ (hcount.trans ?_)
      · have hb := (Nat.lt_floor_add_one r).le
        gcongr
      · gcongr
    rw [mul_pow] at hcount'
    calc
      _ ≤ (7 : ℝ)^d * ((N A r : ℝ) / r^d) := by
        field_simp
        linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- Sum the pointwise estimate on a dyadic interval. The incidence bound
`hI` is the small-box input of the geometric argument. -/
theorem dyadic {ι : Type*} (P : Finset ℕ) (X : ℕ → Finset ι)
    (L A : ℕ → ι → AddSubgroup (Vec d)) {T U r I : ℝ} {m : ℕ}
    (hT : 1 ≤ T) (hP : ∀ p ∈ P, T ≤ p ∧ (p : ℝ) < 2 * T)
    (hf : ∀ p ∈ P, (X p).card ≤ (p + 1)^4)
    (ha : ∀ p ∈ P, ∀ x ∈ X p, L p x ≤ A p x)
    (hi : ∀ p ∈ P, ∀ x ∈ X p, (L p x).index = p^6)
    (hm : (m : ℝ) ≤ T) (hU : 1 ≤ U) (hr : 1 ≤ r) (hs : 2 * m * r ≤ U)
    (hI : (∑ p ∈ P, ∑ x ∈ X p, (N (A p x) r : ℝ)) ≤ I * r^d) :
    m * (∑ p ∈ P, ∑ x ∈ X p, (N (L p x) U : ℝ)) ≤
      (7 : ℝ)^d * (32 + I) * U^d := by
  have hT' : 0 < T := by linarith
  have hp (p : ℕ) (h : p ∈ P) : 0 < p := by exact_mod_cast hT'.trans_le (hP p h).1
  have hd : (P.card : ℝ) ≤ 2 * T := by
    have hsub : P ⊆ Icc 1 ⌊2 * T⌋₊ := by
      intro p h
      exact mem_Icc.mpr ⟨hp p h, Nat.le_floor (hP p h).2.le⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * T)).mp hc
  have h₀ := Dual.dyadic_transfer P X hT' (fun p h => (hP p h).1) hd hf
    (m := m) (C₁ := 7^d) (C₂ := 1) (I := I) (by positivity) (by norm_num)
    (fun p x => (N (L p x) U : ℝ) / U^d) (fun p x => (N (A p x) r : ℝ) / r^d)
  have h₁ : ∀ p ∈ P, ∀ x ∈ X p, (m : ℝ) * ((N (L p x) U : ℝ) / U^d) ≤
      (7 : ℝ)^d * (1 / (p : ℝ)^5 + 1 * ((N (A p x) r : ℝ) / r^d)) := by
    intro p h x hx
    have hmp : m ≤ p := by exact_mod_cast hm.trans (hP p h).1
    rw [one_mul]
    exact pointwise (ha p h x hx) (hp p h) (hi p h x hx) hmp hU hr hs
  have hu : 0 < U := by linarith
  have hr' : 0 < r := by linarith
  specialize h₀ h₁
  simp only [div_eq_mul_inv, ← Finset.sum_mul, one_mul, ← mul_assoc] at h₀
  have hd' := (div_le_iff₀ (pow_pos hr' d)).mpr hI
  rw [div_eq_mul_inv] at hd'
  apply (div_le_iff₀ (pow_pos hu d)).mp
  rw [div_eq_mul_inv]
  exact h₀ hd'

/-- With M = T^η this gives the real-valued saving in the application.
Rounding M down loses a factor of at most two, also for 1 ≤ M < 2. -/
theorem dyadic_saving {ι : Type*} (P : Finset ℕ) (X : ℕ → Finset ι)
    (L A : ℕ → ι → AddSubgroup (Vec d)) {T U r I M : ℝ}
    (hP : ∀ p ∈ P, T ≤ p ∧ (p : ℝ) < 2 * T)
    (hf : ∀ p ∈ P, (X p).card ≤ (p + 1)^4)
    (ha : ∀ p ∈ P, ∀ x ∈ X p, L p x ≤ A p x)
    (hi : ∀ p ∈ P, ∀ x ∈ X p, (L p x).index = p^6)
    (hM : 1 ≤ M) (hm : M ≤ T) (hr : 1 ≤ r) (hs : 2 * M * r ≤ U)
    (hI : (∑ p ∈ P, ∑ x ∈ X p, (N (A p x) r : ℝ)) ≤ I * r^d) :
    M * (∑ p ∈ P, ∑ x ∈ X p, (N (L p x) U : ℝ)) ≤
      2 * (7 : ℝ)^d * (32 + I) * U^d := by
  have hfm := Nat.floor_le (show 0 ≤ M by linarith)
  have h₁ : 1 ≤ (⌊M⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff M).mpr hM
  have h₂ : M ≤ 2 * (⌊M⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one M]
  have hU : 1 ≤ U := by nlinarith
  have hs' : 2 * (⌊M⌋₊ : ℝ) * r ≤ U := by nlinarith
  have hb := dyadic P X L A (hM.trans hm) hP hf ha hi (hfm.trans hm) hU hr hs' hI
  calc
    _ ≤ (2 * (⌊M⌋₊ : ℝ)) * (∑ p ∈ P, ∑ x ∈ X p, (N (L p x) U : ℝ)) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ _ := by linarith

end TwoMarked.Transference

#print axioms TwoMarked.Transference.pointwise
#print axioms TwoMarked.Transference.dyadic_saving
