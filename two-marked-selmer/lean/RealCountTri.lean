import RealCountOrbits

/-! # Irreducibility and the forced zeros in a cusp -/
open Finset Matrix
noncomputable section
namespace TwoMarked.RealCount

open QuarticGap Orbit

def Tri (B : Mat ℤ) (u v w : Fin 4) : ℤ :=
  let a := coef B ∅
  let b := coef B {w}
  let c := coef B {v}
  let d := coef B {v,w}
  let e := coef B {u}
  let f := coef B {u,w}
  let g := coef B {u,v}
  let h := coef B {u,v,w}
  (a*h + d*e - b*g - c*f)^2 - 4*(a*d - b*c)*(e*h - f*g)

/-- Values of all four associated quartics at the first vector. -/
def NoFirstRoot (B : Mat ℤ) : Prop := ∀ i, (quarticOf B i).a ≠ 0

lemma leading (B : Mat ℤ) : (firstQuartic B).a =
    (B 0 0*B 1 3 + B 0 3*B 1 0 - B 0 1*B 1 2 - B 0 2*B 1 1)^2 -
    4 * (B 0 0*B 0 3 - B 0 1*B 0 2) * (B 1 0*B 1 3 - B 1 1*B 1 2) := by
  have h := firstQuartic_eval B 1 0
  simp only [QuarticGap.eval,one_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_one,mul_zero,add_zero] at h
  rw [h]
  simp [qdisc,rightQuad,quad,QuarticGap.slice,unrow,coord,Matrix.vecMul,dotProduct,Fin.sum_univ_four,
    QuarticGap.row,Matrix.det_fin_two]
  ring

def rest (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  ![(1,2,3),(0,2,3),(3,0,1),(2,0,1)] i

lemma quartic_first (B : Mat ℤ) (i : Fin 4) :
    (quarticOf B i).a = Tri B (rest i).1 (rest i).2.1 (rest i).2.2 := by
  rw [quarticOf,leading]
  fin_cases i <;> simp [orient,swapPair,rest,Tri,coef,pos,bit,coord]

lemma tri_swap (B : Mat ℤ) (u v w : Fin 4) : Tri B u v w = Tri B v u w := by
  have h : ({v,u,w} : Index) = {u,v,w} := by exact insert_comm v u {w}
  have h' : ({v,u} : Index) = {u,v} := by ext; simp [or_comm]
  simp only [Tri,h,h']
  ring

lemma tri_swap' (B : Mat ℤ) (u v w : Fin 4) : Tri B u v w = Tri B u w v := by
  have h : ({w,v} : Index) = {v,w} := by ext; simp [or_comm]
  simp only [Tri,h]
  ring


lemma NoFirstRoot.tri {B : Mat ℤ} (h : NoFirstRoot B)
    {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : Tri B u v w ≠ 0 := by
  have hs : ∃ i, rest i = (u,v,w) ∨ rest i = (u,w,v) ∨ rest i = (v,u,w) ∨
      rest i = (v,w,u) ∨ rest i = (w,u,v) ∨ rest i = (w,v,u) := by
    revert u v w
    decide
  obtain ⟨i,hi⟩ := hs
  have hn := h i
  rw [quartic_first] at hn
  rcases hi with h|h|h|h|h|h <;> rw [h] at hn
  · exact hn
  · rwa [tri_swap']
  · rwa [tri_swap]
  · rwa [tri_swap,tri_swap']
  · rwa [tri_swap',tri_swap]
  · rwa [tri_swap,tri_swap',tri_swap]

lemma pair_nonzero {B : Mat ℤ} (h : NoFirstRoot B) (h₀ : coef B ∅ = 0)
    {u v : Fin 4} (huv : u ≠ v) (hu : coef B {u} = 0) (hv : coef B {v} = 0) :
    coef B {u,v} ≠ 0 := by
  have hw : ∃ w, u ≠ w ∧ v ≠ w := by clear hu hv; revert u v; decide
  obtain ⟨w,hw,hw'⟩ := hw
  intro he
  apply h.tri huv hw hw'
  simp [Tri,h₀,hu,hv,he]

lemma third_nonzero {B : Mat ℤ} (h : NoFirstRoot B) (h₀ : coef B ∅ = 0)
    {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : coef B {u} = 0) (hv : coef B {v} = 0) :
    coef B {w} ≠ 0 := by
  intro he
  apply h.tri huv huw hvw
  simp [Tri,h₀,hu,hv,he]

def badSlots (B : Mat ℤ) : Index := univ.filter fun i => coef B {i} = 0

@[simp] lemma mem_badSlots {B : Mat ℤ} {i : Fin 4} :
    i ∈ badSlots B ↔ coef B {i} = 0 := by simp [badSlots]

def zeros (s : Index) : Finset Index := insert ∅ (s.image (fun i => {i}))

@[simp] lemma singleton_mem_zeros {s : Index} {i : Fin 4} :
    ({i} : Index) ∈ zeros s ↔ i ∈ s := by simp [zeros]

lemma forced_pattern {B : Mat ℤ} (h : NoFirstRoot B) (h₀ : coef B ∅ = 0)
    {C : ℝ} {j : Shape} (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s) :
    Pattern C j (zeros (badSlots B)) := by
  by_cases he : badSlots B = ∅
  · simpa [he,zeros] using (Pattern.base (C := C) (j := j))
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  by_cases hi' : badSlots B ⊆ {i}
  · have hs := (subset_singleton_iff.mp hi').resolve_left he
    simpa [hs,zeros] using (Pattern.one (C := C) (j := j) i)
  obtain ⟨k,hk,hki⟩ := not_subset.mp hi'
  have hik : i ≠ k := Ne.symm (mt mem_singleton.mpr hki)
  have hslots : badSlots B = {i,k} := by
    ext w
    constructor
    · intro hw
      by_contra hc
      simp only [mem_insert,mem_singleton,not_or] at hc
      exact third_nonzero h h₀ hik (Ne.symm hc.1) (Ne.symm hc.2) (mem_badSlots.mp hi)
        (mem_badSlots.mp hk) (mem_badSlots.mp hw)
    · intro hw
      rcases mem_insert.mp hw with rfl|h'
      · exact hi
      · rwa [mem_singleton.mp h']
  have hp := pair_nonzero h h₀ hik (mem_badSlots.mp hi) (mem_badSlots.mp hk)
  have hw : 1 ≤ width C j {i,k} := le_trans (by exact_mod_cast Int.one_le_abs hp) (hb _)
  simpa [hslots,zeros] using Pattern.two i k hik hw

lemma forced_zero {B : Mat ℤ} (h₀ : coef B ∅ = 0)
    (u : Fin 4 → ℤ) (s : Index) (hs : s ∈ zeros (badSlots B)) :
    coef (shift u • B) s = 0 := by
  rcases mem_insert.mp hs with rfl|h
  · simpa
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    simp [coef_singleton,h₀,mem_badSlots.mp hi]


lemma complementary_widths {B : Mat ℤ} (h : NoFirstRoot B) (h₀ : coef B ∅ = 0)
    {C : ℝ} (hc : 0 < C) {j : Shape} (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s)
    {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (1 ≤ width C j {u} ∧ 1 ≤ width C j {v,w}) ∨
    (1 ≤ width C j {v} ∧ 1 ≤ width C j {u,w}) ∨
    (1 ≤ width C j {w} ∧ 1 ≤ width C j {u,v}) := by
  have hn {s : Index} (hs : coef B s ≠ 0) : 1 ≤ width C j s :=
    le_trans (by exact_mod_cast Int.one_le_abs hs) (hb s)
  have choice {b c : Fin 4} (hbc : b ≠ c) : 1 ≤ width C j {b,c} := by
    by_cases h' : coef B {b} = 0
    · by_cases h'' : coef B {c} = 0
      · exact hn (pair_nonzero h h₀ hbc h' h'')
      · exact (hn h'').trans (width_mono hc.le _ (by simp))
    · exact (hn h').trans (width_mono hc.le _ (by simp))
  by_cases hu : coef B {u} = 0
  · by_cases hv : coef B {v} = 0
    · exact Or.inr (Or.inr ⟨hn (third_nonzero h h₀ huv huw hvw hu hv),
        hn (pair_nonzero h h₀ huv hu hv)⟩)
    · exact Or.inr (Or.inl ⟨hn hv, choice huw⟩)
  · exact Or.inl ⟨hn hu,choice hvw⟩


lemma slot_bound {C : ℝ} {j : Shape} (hc : 0 < C)
    {i a b c : Fin 4} (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (ha : 1 ≤ width C j {a}) (hp : 1 ≤ width C j {b,c}) : (2 : ℝ)^j i ≤ C := by
  have hi : (2:ℝ)^j i > 0 := by positivity
  have h : width C j {b,c} * ((2:ℝ)^j i)^2 = width C j {i,b,c} := by
    simp [width,weightFactor,hib,hic]
    ring
  have hs : ({i,b,c} : Index) ⊆ ({a} : Index)ᶜ := by
    simp [Ne.symm hia,hab,hac]
  have he : ((2 : ℝ)^j i)^2 ≤ C^2 := by
    calc
      _ ≤ width C j {b,c} * ((2:ℝ)^j i)^2 := le_mul_of_one_le_left (by positivity) hp
      _ ≤ width C j ({a} : Index)ᶜ := h.le.trans (width_mono hc.le _ hs)
      _ ≤ width C j {a} * width C j ({a} : Index)ᶜ :=
        le_mul_of_one_le_left (width_pos hc _ _).le ha
      _ = C^2 := width_compl _ _ _
  nlinarith

theorem shape_bound {B : Mat ℤ} (h : NoFirstRoot B) (h₀ : coef B ∅ = 0)
    {C : ℝ} (hc : 0 < C) {j : Shape} (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s)
    (i : Fin 4) : (2 : ℝ)^j i ≤ C := by
  have hrest : ∃ u v w : Fin 4, i ≠ u ∧ i ≠ v ∧ i ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    revert i; decide
  obtain ⟨u,v,w,hiu,hiv,hiw,huv,huw,hvw⟩ := hrest
  rcases complementary_widths h h₀ hc hb huv huw hvw with ⟨ha,hp⟩|⟨ha,hp⟩|⟨ha,hp⟩
  · exact slot_bound hc hiu hiv hiw huv huw ha hp
  · exact slot_bound hc hiv hiu hiw huv.symm hvw ha hp
  · exact slot_bound hc hiw hiu hiv huw.symm hvw.symm ha hp

end TwoMarked.RealCount

