import ComparisonLabelDiagonal

/-! # The local conditions implicit in the finite sieve cutoff

Outside 2 and 3 every integral tensor already has integral undilated
invariants. Thus the diagonal equivalence needs only the primes dividing
6m. Here the same statement is transferred to the actual finite weights. -/

noncomputable section
open scoped Classical
namespace TwoMarked.Comparison.Tensor
open LocalLift Coverage

variable {m : ℕ} (u : Quad m) (q : ℕ) (p : ℕ) [hp : Fact p.Prime]

private theorem inv_integers (n : ℕ) (hn : ¬p ∣ n) :
    (n:ℚ_[p])⁻¹ ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
  have e : ‖(n:ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    (hp.out.coprime_iff_not_dvd.mpr hn)
  exact ⟨⟨(n:ℚ_[p])⁻¹,by change ‖(n:ℚ_[p])⁻¹‖ ≤ 1; rw [norm_inv,e,inv_one]⟩,rfl⟩

/-- Integrality of all four coordinates after *undoing* the dilation by 4. -/
theorem integral_readLabel (h : 3 < p) (z : Index → ℤ_[p]) :
    ∃ x, includeLabel p x = readLabel (padicMatrix z) := by
  let φ := algebraMap ℤ_[p] ℚ_[p]
  let R := φ.range
  let B : Orbit.Mat ℤ_[p] := Matrix.of fun i j => z (i,j)
  let A := padicMatrix z
  have ha : A = φ.mapMatrix B := rfl
  have hc (i : ℕ) : (Orbit.gram A).charpoly.coeff i ∈ R := by
    rw [ha,← Orbit.map_gram, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_map]
    exact ⟨_,rfl⟩
  have hd : A.det ∈ R := by
    rw [ha,← RingHom.map_det]
    exact ⟨_,rfl⟩
  have h₂ : ¬ p ∣ 2 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
  have h₃ : ¬ p ∣ 3 := fun d => h.not_ge (Nat.le_of_dvd (by decide) d)
  have he : (2:ℚ_[p])⁻¹ ∈ R := by simpa only [Nat.cast_ofNat] using inv_integers p 2 h₂
  have hf : (4:ℚ_[p])⁻¹ ∈ R := by
    have h₄ : ¬ p ∣ 2*2 := mt hp.out.dvd_or_dvd (not_or.mpr ⟨h₂,h₂⟩)
    simpa only [Nat.cast_ofNat] using inv_integers p 4 h₄
  have hg : (6:ℚ_[p])⁻¹ ∈ R := by
    have h₆ : ¬ p ∣ 2*3 := mt hp.out.dvd_or_dvd (not_or.mpr ⟨h₂,h₃⟩)
    simpa only [Nat.cast_ofNat] using inv_integers p 6 h₆
  have ab : (Orbit.label A).1 ∈ R := by
    change -(Orbit.gram A).charpoly.coeff 3 / 2 ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.neg_mem (hc 3)) he
  have rb : (Orbit.label A).2.2.1 ∈ R := by
    change ((Orbit.label A).1^2 - (Orbit.gram A).charpoly.coeff 2) / 6 ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.sub_mem (R.pow_mem ab _) (hc 2)) hg
  have bb : (Orbit.label A).2.1 ∈ R := by
    change (2 * (Orbit.label A).1 * (Orbit.label A).2.2.1 -
      (Orbit.gram A).charpoly.coeff 1) / 4 ∈ R
    rw [div_eq_mul_inv]
    have nd : (2:ℚ_[p]) ∈ R := by simp
    exact R.mul_mem (R.sub_mem (R.mul_mem (R.mul_mem nd ab) rb) (hc 1)) hf
  have sb : (Orbit.label A).2.2.2 ∈ R := by
    change (A.det - (Orbit.label A).2.2.1)/2 ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.sub_mem hd rb) he
  have hall (i : Fin 4) : readLabel A i ∈ φ.range := by
    fin_cases i
    · exact R.mul_mem hf ab
    · exact R.mul_mem (R.pow_mem hf 3) bb
    · exact R.mul_mem (R.pow_mem hf 2) rb
    · exact R.mul_mem (R.pow_mem hf 2) sb
  choose x hx using fun i => RingHom.mem_range.mp (hall i)
  exact ⟨x,funext hx⟩

theorem label_univ (h : ¬p ∣ m) : labelCell u p = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  unfold labelCell
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  have hs : Subsingleton (Fin 4 → ZMod (p^0)) := by rw [pow_zero];infer_instance
  exact hs.elim _ _

theorem mask_univ (h : 3 < p) (hm : ¬p ∣ m) : labelMask u p = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨x,hx⟩ := integral_readLabel p h z
  exact ⟨x,by rw [label_univ u p hm];trivial,hx⟩

theorem hit_weight_away (h : 3 < p) (hm : ¬p ∣ m) (hq : p ≠ q) :
    (tests u q p).hit.indicator (tests u q p).weight =
      finiteWeight (splitMask p) Not := by
  rw [hit_eq,mask_univ u p h hm,Set.univ_inter]
  simp [accept,hq]

theorem weight_ne_zero (z : Index → ℤ_[p]) :
    (tests u q p).weight z ≠ 0 ↔ regular z ∧ z ∈ labelMask u p ∧
      Soluble (padicMatrix z) ∧ (p = q → HasRoot (padicMatrix z)) := by
  change finiteWeight (labelMask u p) (accept q p) z ≠ 0 ↔ _
  unfold finiteWeight
  split
  next hh =>
    have := choices_pos hh.1
    exact iff_of_true (by positivity) hh
  next hh => exact iff_of_false (not_not.mpr rfl) hh

variable [NeZero m]

theorem finite_diagonal_iff {P : ℕ} (hP : 3 ≤ P) (hm : m ≤ P) (z : Index → ℤ) :
    (∀ (a : ℕ) [Fact a.Prime], a ≤ P → (fun i => (z i : ℤ_[a])) ∈ labelMask u a) ↔
      ∃ x, HasLabel z x ∧ Frequency.residue m x = u := by
  rw [← diagonal_iff]
  refine ⟨fun hs a ha => ?_,fun hs a _ _ => hs a⟩
  by_cases h : a ≤ P
  · exact hs _ h
  rw [mask_univ u a (by omega) (fun d => h ((Nat.le_of_dvd (NeZero.pos m) d).trans hm))]
  trivial

theorem label_of_atCut {P : ℕ} (hP : 3 ≤ P) (hm : m ≤ P) (z : Index → ℤ)
    (hz : atCut (tests u q) P z ≠ 0) : ∃ x, HasLabel z x ∧ Frequency.residue m x = u := by
  apply (finite_diagonal_iff u hP hm z).mp
  intro a ha hl
  have he := Finset.prod_ne_zero_iff.mp hz a
    (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hl,ha.out⟩)
  rw [eval_prime] at he
  exact ((weight_ne_zero u q a _).mp he).2.1

#print axioms label_of_atCut
#print axioms hit_weight_away

end TwoMarked.Comparison.Tensor
