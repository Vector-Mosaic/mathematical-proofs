import IncidenceRulingMap
import GeometricSieveChartPairs

/-!
# The one-parameter support outside the shifted Gram case

The eleven parameter image and the bounded list of failed integer
tests are combined only at the last counting step. The same tensor at
different primes incurs a separate count at each prime.
-/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.GeometricSieve
open scoped Classical
noncomputable section

abbrev Test := RulingIndex ⊕ TestIndex
abbrev Tag := CastIndex ⊕ CastIndex

def charts : Tag → PolynomialMap := Sum.elim rulingMap pairMap
def tests (B : Tensor) : Test → ℤ := Sum.elim (rulingTest B) (pairTest B)

def special (B : Tensor) (p : ℕ) : Prop :=
  (∃ z, onChart (charts z) 1 B p) ∧
  (∃ i, (p:ℤ) ∣ tests B i ∧ tests B i ≠ 0)

def smallCurves (r : ℝ) (p : ℕ) := (cube 16 ⌊r⌋₊).filter fun B => special B p

theorem boxsize {B : Tensor} {r : ℝ} (hr : 0 ≤ r)
    (hb : B ∈ cube 16 ⌊r⌋₊) (n : Fin 16) : |(B n : ℝ)| ≤ r := by
  apply le_trans _ (Nat.floor_le hr)
  exact_mod_cast abs_le.mpr (mem_cube.mp hb n)

theorem smallCurves_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ r < p) →
      (∑ p ∈ P, ((smallCurves r p).card:ℝ)) ≤ C * r^12 := by
  obtain ⟨C,hC,h⟩ := chart_sum (d:=11) (k:=5) charts (fun _ => 1)
    (fun _ => one_ne_zero) (by decide) Test 512 4
  refine ⟨C,hC,?_⟩
  intro r hr P hp
  apply h r hr tests P _ hp
  intro p _ B hB
  obtain ⟨hB,hz,i,hd,hn⟩ := mem_filter.mp hB
  have hb := boxsize (by linarith : 0 ≤ r) hB
  refine ⟨hb,hz,i,hd,hn,?_⟩
  rcases i with i|i
  · exact (rulingTest_size hb i).trans_eq (by norm_num; ring)
  exact (pairTest_size hb i).trans (by norm_num; gcongr; norm_num)

def shifted {p : ℕ} [Fact p.Prime] (B : Tensor) (X : Finset (Flag p)) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, B ∈ A x ∧ B ∈ A y ∧ fullCase B x y

theorem curve_reduction {p : ℕ} [Fact p.Prime] {B : Tensor} (X : Finset (Flag p))
    (ha : ∀ t ∈ X, Balanced t) (h₂ : (2:ZMod p) ≠ 0)
    {r : ℝ} (hr : 8*(2*r)^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hr' : 0 ≤ r)
    (hB : B ∈ cube 16 ⌊r⌋₊) (hn : B ≠ 0) (h : lineWitness (X.filter fun x => B ∈ A x)) :
    B ∈ surfaceBox ⌊r⌋₊ ∨ B ∈ smallCurves r p ∨ shifted B X := by
  have hb := boxsize hr' hB
  have he : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2 := by nlinarith
  obtain ⟨x,hx,y,hy,z,_,hu,hv,_,h'⟩ := alternatives_of_line X ha h₂ hb he hn h
  rcases h' with h₁|h₁|h₁
  · obtain ⟨a,hchart⟩ := ruling_image h₁
    obtain ⟨b,hd,hn⟩ := ruling_primes (ha _ hy) h₂ hb hr hn h₁
    exact .inr (.inl (mem_filter.mpr ⟨hB,⟨.inl a,hchart⟩,.inl b,hd,hn⟩))
  · rcases pair_primes (ha _ hy) h₂ hb (by nlinarith) hn h₁ with htest | ⟨D,hD,hd⟩
    · obtain ⟨b,hd,hn'⟩ := htest
      obtain ⟨a,hchart⟩ := pair_image (ha _ hy) hb he hn h₁
      exact .inr (.inl (mem_filter.mpr ⟨hB,⟨.inr a,hchart⟩,.inr b,hd,hn'⟩))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨a,rfl⟩ := index.surjective i
    exact .inl (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_univ _,hD⟩,
      mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hB,hd,hi⟩⟩⟩)
  exact .inr (.inr ⟨x,hx,y,hy,hu,hv,h₁⟩)

def incidences (r : ℝ) (p : ℕ) (X : Finset (Flag p)) : Finset Tensor :=
  (cube 16 ⌊r⌋₊).filter fun B => B ≠ 0 ∧ lineWitness (X.filter fun x => B ∈ A x)

def shiftedBox (r : ℝ) (p : ℕ) (X : Finset (Flag p)) : Finset Tensor :=
  (cube 16 ⌊r⌋₊).filter fun B => ∃ _ : Fact p.Prime, shifted B X

theorem support {p : ℕ} (hp : p.Prime) (X : Finset (Flag p))
    (ha : ∀ t ∈ X, Balanced t) (hp' : 2 < p)
    {r : ℝ} (hr : 8*(2*r)^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hr' : 0 ≤ r) :
    incidences r p X ⊆ surfaceBox ⌊r⌋₊ ∪ smallCurves r p ∪ shiftedBox r p X := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₂ : (2:ZMod p) ≠ 0 := by
    have he : ((2:ℕ):ZMod p) ≠ 0 := by
      intro e
      exact hp'.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    exact_mod_cast he
  intro B h
  obtain ⟨hB,hn,h⟩ := mem_filter.mp h
  rcases curve_reduction X ha h₂ hr hr' hB hn h with h|h|h
  · exact mem_union_left _ (mem_union_left _ h)
  · exact mem_union_left _ (mem_union_right _ h)
  exact mem_union_right _ (mem_filter.mpr ⟨hB,⟨inferInstance,h⟩⟩)

theorem large_scale {T : ℝ} {p : ℕ} (hT : 1048576 ≤ T) (hp : T ≤ p) :
    8*(2*T^((1:ℝ)/3+1/35976))^2 < ((p : ℝ)^((49 : ℝ)/100))^2 := by
  have ht : 1 < T := by linarith
  have ht' : 0 ≤ T := by linarith
  have he : (32 : ℝ) ≤ T^((1:ℝ)/4) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast ht',show (1:ℝ)/4 * ↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num
    exact hT
  calc
    _ = 32*(T^((1:ℝ)/3+1/35976))^2 := by ring
    _ ≤ (T^((1:ℝ)/4))*(T^((1:ℝ)/3+1/35976))^2 := by gcongr
    _ < (T^((49:ℝ)/100))^2 := by
      rw [← Real.rpow_mul_natCast ht',← Real.rpow_mul_natCast ht',
        ← Real.rpow_add (by linarith : 0 < T)]
      apply Real.rpow_lt_rpow_of_exponent_lt ht
      norm_num
    _ ≤ _ := by gcongr

def captured {P : Finset ℕ} {r σ K : ℝ} {d : ℕ}
    (C : Cover P r σ K d) (S : ℕ → Finset Tensor) : Prop :=
  ∀ p ∈ P, S p ⊆ C.E ∪ C.F p

def singleBox (r : ℝ) (p : ℕ) (X : Finset (Flag p)) :=
  (cube 16 ⌊r⌋₊).filter fun B => B ≠ 0 ∧ (X.filter fun x => B ∈ A x).Nonempty

theorem from_residual :
    ∃ A : ℝ, 0 < A ∧ ∀ (T K : ℝ) (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)),
      1048576 ≤ T → 0 ≤ K →
      (∀ p ∈ P, p.Prime ∧ T ≤ p) → (∀ p ∈ P, ∀ x ∈ X p, Balanced x) →
      let r := T^((1:ℝ)/3+1/35976)
      ∀ (s : Cover P r (1/35976) K 13) (g : Cover P r (1/35976) K 10),
      captured s (fun p => singleBox r p (X p)) →
      captured g (fun p => shiftedBox r p (X p)) →
      Nonempty (LowerPatterns P X r (1/35976) (A + K)) := by
  obtain ⟨C,hC,hbound⟩ := smallCurves_bound
  refine ⟨C + 559872,by linarith,?_⟩
  intro T K P X hT hK hp ha r s g hs hg
  have ht : 1 < T := by linarith
  have ht' : 0 ≤ T := by linarith
  have hr : 2 ≤ r := by
    have he : (2:ℝ) ≤ T^((1:ℝ)/4) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
      rw [← Real.rpow_mul_natCast ht',show (1:ℝ)/4 * ↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
      norm_num
      linarith
    exact he.trans (Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num))
  have hr' : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  let A := C + 559872
  have ha' : K ≤ A + K := by unfold A; linarith
  have hP (p) (h : p ∈ P) : p.Prime ∧ r < p := by
    refine ⟨(hp p h).1,lt_of_lt_of_le ?_ (hp p h).2⟩
    exact (Real.rpow_lt_rpow_of_exponent_lt ht (by norm_num :
      (1:ℝ)/3+1/35976 < 1)).trans_eq (Real.rpow_one T)
  have hE : ((surfaceBox ⌊r⌋₊ ∪ g.E).card:ℝ) ≤ (A+K)*r^10*r^((1:ℝ)/35976) := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,add_mul,add_mul]
    apply add_le_add _ g.exact_bound
    apply (surface_real hr').trans
    have hl : 559872 ≤ A := by unfold A; linarith
    have hA : 0 ≤ A := by linarith
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ A*r^10)
      (Real.one_le_rpow hr' (by norm_num : (0:ℝ) ≤ 1/35976)))
    exact mul_le_mul hl (pow_le_pow_right₀ hr' (by decide)) (by positivity) hA
  have hF : (∑ p ∈ P, ((smallCurves r p ∪ g.F p).card:ℝ)) ≤ (A+K)*r^13 := by
    calc
      _ ≤ ∑ p ∈ P, (((smallCurves r p).card:ℝ) + ((g.F p).card:ℝ)) := by
        apply sum_le_sum
        intro p _
        exact_mod_cast card_union_le _ _
      _ ≤ _ := by
        rw [sum_add_distrib,add_mul]
        apply add_le_add _ g.mod_bound
        exact (hbound r hr P hP).trans
          (mul_le_mul (by unfold A; linarith) (pow_le_pow_right₀ hr' (by decide))
            (by positivity) (by unfold A; positivity))
  have he : (s.E.card:ℝ) ≤ (A+K)*r^13*r^((1:ℝ)/35976) := s.exact_bound.trans (by gcongr)
  have hf : (∑ p ∈ P, ((s.F p).card:ℝ)) ≤ (A+K)*r^(13+3) := s.mod_bound.trans (by gcongr)
  refine ⟨⟨⟨s.E,s.F,he,hf⟩,⟨_,fun p => smallCurves r p ∪ g.F p,hE,hF⟩,?_⟩⟩
  intro p hm B hb hn
  refine ⟨fun h => hs p hm (mem_filter.mpr ⟨hb,hn,h⟩),fun h => ?_⟩
  have hp' : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith [(hp p hm).2])
  have hh := support (hp p hm).1 (X p) (ha p hm) hp' (large_scale hT (hp p hm).2) hr₀.le
    (show B ∈ incidences r p (X p) from mem_filter.mpr ⟨hb,hn,h⟩)
  change B ∈ (surfaceBox ⌊r⌋₊ ∪ g.E) ∪ (smallCurves r p ∪ g.F p)
  rcases mem_union.mp hh with h'|h'
  · simp only [mem_union] at h' ⊢
    tauto
  have hh' := hg p hm h'
  simp only [mem_union] at hh' ⊢
  tauto

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.smallCurves_bound
#print axioms TwoMarked.Incidence.Chart.curve_reduction
#print axioms TwoMarked.Incidence.Chart.from_residual
