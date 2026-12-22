import RepulsionFinite

/-! # Joining the local colours on the original model

Each colour comprises a scale dividing the discriminant, local components
on the divided model, and the real colour. The resulting estimate is
uniform in the coefficients. No lower bound for positive canonical heights
is needed. -/

noncomputable section
namespace TwoMarked.Repulsion
open Component Finset

variable {A B t a b : ℤ} {z w : Pair} {N d : ℕ}

private lemma code_size (hd : (short a b).Δ ≠ 0)
    (hdv : (short a b).Δ.natAbs ∣ d) (hn : d ≠ 0) :
    Fintype.card (FiniteColor a b) ≤ d.divisors.card ^ 6 :=
  (finite_color_card hd).trans (Nat.pow_le_pow_left
    (card_le_card (Nat.divisors_subset_of_dvd hn hdv)) _)

/-- Embed every local product in the same ambient set. -/
private def finiteCode (hd : (short a b).Δ ≠ 0) (hdv : (short a b).Δ.natAbs ∣ d)
    (hn : d ≠ 0) (w : Pair) : Fin (d.divisors.card ^ 6) :=
  Fin.castLE (code_size hd hdv hn) (Fintype.equivFin _ ((finite_coloring hd).choose w))

private lemma common_code (hd : (short a b).Δ ≠ 0) (hdv : (short a b).Δ.natAbs ∣ d)
    (hn : d ≠ 0) (hz : OnCurve a b z) (hw : OnCurve a b w)
    (hz' : Reduced a b z) (hw' : Reduced a b w)
    (heq : finiteCode hd hdv hn z = finiteCode hd hdv hn w) :
    PrimitiveOrbit (point a b z - point a b w) :=
  (finite_coloring hd).choose_spec z w hz hw hz' hw'
    ((Fintype.equivFin _).injective ((Fin.castLE_injective _) heq))

/-- The first entry records the scale, which divides the discriminant. -/
abbrev Color (d N : ℕ) := ↥d.divisors × Fin (d.divisors.card^6) × RealColor N

private def IsColor (A B : ℤ) (z : Pair) (c : Color (short A B).Δ.natAbs N) : Prop :=
  let t := (c.1.val : ℤ)
  let d := (short A B).Δ.natAbs
  ∃ a b : ℤ, ∃ w : Pair, ∃ hd : (short a b).Δ ≠ 0,
    ∃ hdv : (short a b).Δ.natAbs ∣ d, ∃ hn : d ≠ 0,
      A = t^4*a ∧ B = t^6*b ∧ z = scale t w ∧ Reduced a b w ∧
      finiteCode hd hdv hn w = c.2.1 ∧ Colored a b w c.2.2

private lemma abs_divided (ht : t ≠ 0) (k : ℕ) (a : ℤ) :
    |(a:ℝ)| ≤ |((t^k*a:ℤ):ℝ)| := by
  rw [Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (one_le_pow₀ (by exact_mod_cast Int.one_le_abs ht))

private lemma assigned_color (hd : (short A B).Δ ≠ 0)
    (ha : |(A:ℝ)| ≤ ((2:ℝ)^N)^4) (hb : |(B:ℝ)| ≤ ((2:ℝ)^N)^6)
    (hx : |(z.1:ℝ)| ≤ ((2:ℝ)^N)^2) (hy : |(z.2:ℝ)| ≤ ((2:ℝ)^N)^3) :
    ∃ c : Color (short A B).Δ.natAbs N, IsColor A B z c := by
  obtain ⟨t,ht,a,b,w,rfl,rfl,rfl,hr⟩ := reduced_exists hd z
  have hn := (Int.natAbs_pos.mpr hd).ne'
  have ht' : (t:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht).1 (Nat.pos_of_ne_zero hn)).ne'
  have hd' : (short a b).Δ ≠ 0 := fun h => hd (by rw [delta_scale,h,mul_zero])
  have hdv : (short a b).Δ.natAbs ∣ (short ((t:ℤ)^4*a) ((t:ℤ)^6*b)).Δ.natAbs := by
    rw [delta_scale,Int.natAbs_mul]
    exact dvd_mul_left _ _
  obtain ⟨i,hi⟩ := exists_color (N:=N) (z:=w)
    ((abs_divided ht' 4 a).trans ha) ((abs_divided ht' 6 b).trans hb)
    ((abs_divided ht' 2 w.1).trans hx) ((abs_divided ht' 3 w.2).trans hy)
  exact ⟨(⟨t,ht⟩,finiteCode hd' hdv hn w,i),a,b,w,hd',hdv,hn,rfl,rfl,rfl,hr,rfl,hi⟩

private theorem common_color (c : Color (short A B).Δ.natAbs N)
    (hz : OnCurve A B z) (hw : OnCurve A B w) (hne : z ≠ w)
    (hz' : IsColor A B z c) (hw' : IsColor A B w c) :
    Gap (point A B z) (point A B w) := by
  obtain ⟨⟨t,ht⟩,j,i⟩ := c
  have ht' : (t:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ht).2)).ne'
  unfold IsColor at hz' hw'
  dsimp only at hz' hw'
  obtain ⟨a,b,z',hd,hdv,hn,rfl,rfl,rfl,hz₀,hj,hi⟩ := hz'
  obtain ⟨a',b',w',_,_,_,ha,hb,rfl,hw₀,hj',hi'⟩ := hw'
  have h₁ : a = a' := mul_left_cancel₀ (pow_ne_zero _ ht') ha
  have h₂ : b = b' := mul_left_cancel₀ (pow_ne_zero _ ht') hb
  subst a' b'
  have hz₁ := (OnCurve.scale_iff ht').mp hz
  have hw₁ := (OnCurve.scale_iff ht').mp hw
  have hc : z' ≠ w' := fun he => hne (congrArg (scale (t:ℤ)) he)
  exact gap_of_color ht' hd hz₁ hw₁ hc hi hi'
    (common_code hd hdv hn hz₁ hw₁ hz₀ hw₀ (hj.trans hj'.symm))

/-- The integral-point partition. Distinct points in any one class have
a difference of positive height at least as large as either height. -/
theorem partition (hd : (short A B).Δ ≠ 0)
    (ha : |(A:ℝ)| ≤ ((2:ℝ)^N)^4) (hb : |(B:ℝ)| ≤ ((2:ℝ)^N)^6)
    {s : Finset Pair}
    (hs : ∀ z ∈ s, OnCurve A B z ∧ |(z.1:ℝ)| ≤ ((2:ℝ)^N)^2 ∧ |(z.2:ℝ)| ≤ ((2:ℝ)^N)^3) :
    ∃ c : ↥s → Color (short A B).Δ.natAbs N,
      ∀ z w, z ≠ w → c z = c w → Gap (point A B z.val) (point A B w.val) := by
  have h (z : ↥s) := assigned_color hd ha hb (hs z z.property).2.1 (hs z z.property).2.2
  refine ⟨fun z => (h z).choose,?_⟩
  intro z w hne he
  apply common_color (h w).choose (hs z z.property).1 (hs w w.property).1
    (fun h => hne (Subtype.ext h)) _ (h w).choose_spec
  change (h z).choose = (h w).choose at he
  rw [← he]
  exact (h z).choose_spec

theorem color_card (d N : ℕ) :
    Fintype.card (Color d N) ≤ d.divisors.card^7 * (300000*(N+1)^3) := by
  simp only [Color,RealColor,ArchIndex,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_bool,Fintype.card_fin,ZMod.card,Fintype.card_coe]
  unfold resolution
  have h : 2*2 + (N+1)*((3*N+1)*(2*(2*(2*(3*(4096*(N+1))+1))))) ≤ 300000*(N+1)^3 := by
    nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^2)]
  rw [← mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ h

end TwoMarked.Repulsion
