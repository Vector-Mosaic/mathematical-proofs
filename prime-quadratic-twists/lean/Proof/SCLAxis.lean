import TCUniformization

/-!
# Period bases adapted to complex conjugation

An integral change of basis puts the primitive generator of a chosen
conjugation eigenspace first. The exact complex lattice is preserved.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Complex
open scoped Classical ComplexConjugate

private theorem transverse (L : PeriodPair) (s : ℤ) (hs : s ≠ 0)
    (h : conj L.ω₁ = s • L.ω₁) : conj L.ω₂ ≠ s • L.ω₂ := by
  intro h'
  have hr : conj (L.ω₁ / L.ω₂) = L.ω₁ / L.ω₂ := by
    rw [map_div₀, h, h', zsmul_eq_mul, zsmul_eq_mul,
      mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hs)]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hr
  have ht : r • L.ω₂ ≠ L.ω₁ := (linearIndependent_fin2.mp L.indep).2 r
  rw [Complex.real_smul, ← hr, div_mul_cancel₀ _ L.ω₂_ne_zero] at ht
  exact ht rfl

private theorem on_axis (L : PeriodPair) (hc : ∀ z ∈ L.lattice, conj z ∈ L.lattice)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ w ∈ L.lattice, w ≠ 0 ∧ conj w = s • w := by
  have he : ∃ z ∈ L.lattice, conj z + s • z ≠ 0 := by
    by_contra! h
    have hx (z : ℂ) (hz : z ∈ L.lattice) : conj z = (-s) • z := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (h z hz)
    exact transverse L (-s) (by omega) (hx _ L.ω₁_mem_lattice) (hx _ L.ω₂_mem_lattice)
  obtain ⟨z,hz,hn⟩ := he
  refine ⟨_, L.lattice.add_mem (hc z hz) (L.lattice.smul_mem s hz), hn, ?_⟩
  rcases hs with rfl | rfl
  · simp [add_comm]
  · simp [add_comm]

/-- Completing a primitive integer row to a determinant-one matrix. -/
private theorem complete_row (L : PeriodPair) (a b : ℤ) (h : a.gcd b = 1) :
    ∃ A : PeriodPair, A.lattice = L.lattice ∧ A.ω₁ = (a:ℂ)*L.ω₁ + (b:ℂ)*L.ω₂ := by
  obtain ⟨u,v,hu⟩ := (show IsCoprime a b from Int.isCoprime_iff_nat_coprime.mpr h)
  have hu' : (u:ℝ)*a + (v:ℝ)*b = 1 := by exact_mod_cast hu
  have hu'' : (u:ℂ)*a + (v:ℂ)*b = 1 := by exact_mod_cast hu
  let x := (a:ℂ)*L.ω₁ + (b:ℂ)*L.ω₂
  let y := -(v:ℂ)*L.ω₁ + (u:ℂ)*L.ω₂
  have ind : LinearIndependent ℝ ![x,y] := by
    apply LinearIndependent.pair_iff.mpr
    intro r t hrt
    have he : (r*a-t*v : ℝ) • L.ω₁ + (r*b+t*u : ℝ) • L.ω₂ = 0 := by
      simp only [x, y, Complex.real_smul] at hrt ⊢
      push_cast
      linear_combination hrt
    obtain ⟨h₁,h₂⟩ := L.indep.eq_zero_of_pair he
    constructor
    · linear_combination (u:ℝ)*h₁ + (v:ℝ)*h₂ - r*hu'
    · linear_combination -(b:ℝ)*h₁ + (a:ℝ)*h₂ - t*hu'
  let A : PeriodPair := ⟨x,y,ind⟩
  refine ⟨A, ?_, rfl⟩
  ext z
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m,n,rfl⟩
    refine ⟨m*a-n*v,m*b+n*u,?_⟩
    change _ = (m:ℂ)*x + (n:ℂ)*y
    unfold x y
    push_cast
    ring
  · rintro ⟨m,n,rfl⟩
    refine ⟨m*u+n*v,n*a-m*b,?_⟩
    change ((m*u+n*v:ℤ):ℂ)*x + ((n*a-m*b:ℤ):ℂ)*y = _
    unfold x y
    push_cast
    linear_combination ((m:ℂ)*L.ω₁ + (n:ℂ)*L.ω₂) * hu''

/-- Every period on the chosen real or imaginary axis is an integral
multiple of the new first period. -/
theorem axis_basis (L : PeriodPair) (hc : ∀ z ∈ L.lattice, conj z ∈ L.lattice)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ A : PeriodPair, A.lattice = L.lattice ∧
      ∀ w ∈ L.lattice, conj w = s • w → ∃ k : ℤ, w = k • A.ω₁ := by
  obtain ⟨w,hw,hn,he⟩ := on_axis L hc s hs
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp hw
  have hg : 0 < m.gcd n := by
    apply Nat.pos_of_ne_zero
    intro h0
    obtain ⟨hm,hn'⟩ := Int.gcd_eq_zero_iff.mp h0
    exact hn (by simpa [hm,hn'] using h.symm)
  obtain ⟨a,b,hab,hma,hnb⟩ := Int.exists_gcd_one hg
  obtain ⟨A,hA,hx⟩ := complete_row L a b hab
  have heq : (m.gcd n : ℂ) * A.ω₁ = w := by
    set d := m.gcd n
    rw [hx, ← h, hma, hnb]
    push_cast
    ring
  have hax : conj A.ω₁ = s • A.ω₁ := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg.ne' : (m.gcd n : ℂ) ≠ 0)
    rw [← heq, map_mul, map_natCast, zsmul_eq_mul] at he
    rw [zsmul_eq_mul, he]
    ring
  refine ⟨A,hA,?_⟩
  intro z hz hz'
  rw [← hA] at hz
  obtain ⟨k,l,rfl⟩ := PeriodPair.mem_lattice.mp hz
  have hy := transverse A s (by omega) hax
  have hl : (l:ℂ) * (conj A.ω₂ - s • A.ω₂) = 0 := by
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, hax] at hz'
    simp only [zsmul_eq_mul] at hz' ⊢
    linear_combination hz'
  have hl' := (mul_eq_zero.mp hl).resolve_right (sub_ne_zero.mpr hy)
  exact ⟨k, by rw [hl', zero_mul, add_zero, zsmul_eq_mul]⟩

#print axioms axis_basis

end PrimeTwists.ShaProof
