import IncidenceSingular

/-!
# From arbitrarily many singular flags to witnesses on at most four flags

Choose a centre x. The sixteen reciprocal charts are indexed by the
set of slots in which another point differs from x. Two points in a
single chart witness an affine line in its coordinates. If the chart
contains two different points with the same i-th coordinate and a
third with a different i-th coordinate, the points span at least a
plane. We only use the discrete patterns in this file.
-/
namespace TwoMarked.Incidence
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ}

def slots (x y : Flag p) := univ.filter fun i => x i ≠ y i

def lineWitness (S : Finset (Flag p)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, slots x y = slots x z ∧ y ≠ z

def planeWitness (S : Finset (Flag p)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S,
    slots x y = slots x z ∧ slots x y = slots x w ∧
      y ≠ z ∧ ∃ i, y i = z i ∧ y i ≠ w i

theorem line_of_card (S : Finset (Flag p)) (hs : 16 < S.card) : lineWitness S := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  by_contra hn
  have hi : Set.InjOn (slots x) ↑S := by
    intro y hy z hz e
    exact by_contradiction fun h => hn ⟨x,hx,y,hy,z,hz,e,h⟩
  have h := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) hi
  simp only [card_univ,Fintype.card_finset,Fintype.card_fin] at h
  omega

theorem plane_of_card [NeZero p] (S : Finset (Flag p)) (hs : 16*(p+1) < S.card) :
    planeWitness S := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  by_contra hn
  have hcap : ∀ D ∈ (univ : Finset (Finset (Fin 4))),
      (S.filter fun y => slots x y = D).card ≤ p+1 := by
    intro D _
    let Y := S.filter fun y => slots x y = D
    by_cases h : Y.card ≤ 1
    · exact h.trans (by omega)
    rw [card_le_one] at h
    push Not at h
    obtain ⟨a,ha,b,hb,hab⟩ := h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
    have inj : Set.InjOn (fun y : Flag p => y i) ↑Y := by
      intro y hy z hz he
      obtain ⟨hy',hD⟩ := mem_filter.mp hy
      obtain ⟨hz',hD'⟩ := mem_filter.mp hz
      by_contra hne
      by_cases hya : y i = a i
      · obtain ⟨hb',hDb⟩ := mem_filter.mp hb
        exact hn ⟨x,hx,y,hy',z,hz',b,hb',hD.trans hD'.symm,hD.trans hDb.symm,hne,
          i,he,hya ▸ hi⟩
      · obtain ⟨ha',hDa⟩ := mem_filter.mp ha
        exact hn ⟨x,hx,y,hy',z,hz',a,ha',hD.trans hD'.symm,hD.trans hDa.symm,hne,
          i,he,hya⟩
    have hh := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) inj
    simpa [Y,ZMod.card] using hh
  have h := card_le_mul_card_image_of_maps_to
    (f := slots x) (s := S) (t := univ) (fun _ _ => mem_univ _) (p+1) hcap
  rw [card_univ,Fintype.card_finset,Fintype.card_fin] at h
  omega

theorem small_nonzero {r : ℝ} (hp : r < p) (B : Tensor)
    (hb : B ∈ cube 16 ⌊r⌋₊) (hn : B ≠ 0) (hr : 0 ≤ r) :
    ∃ i, ¬ (p : ℤ) ∣ B i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨i,?_⟩
  intro hd
  have h₁ := Int.le_of_dvd (abs_pos.mpr (show B i ≠ 0 from hi)) (show (p : ℤ) ∣ |B i| by rw [dvd_abs]; exact hd)
  have h₂ := mem_cube.mp hb i
  have hu := abs_le.mpr h₂
  have h₃ : ⌊r⌋₊ < p := (Nat.floor_lt hr).mpr hp
  omega

theorem wt_nonneg {P : Finset ℕ} {r σ K : ℝ} {d : ℕ} (C : Cover P r σ K d)
    (p : ℕ) (B : Tensor) : 0 ≤ C.wt p B := by
  unfold Cover.wt hit
  positivity

theorem wt_one {P : Finset ℕ} {r σ K : ℝ} {d : ℕ} (C : Cover P r σ K d)
    {p : ℕ} {B : Tensor} (h : B ∈ C.E ∪ C.F p) : 1 ≤ C.wt p B := by
  unfold Cover.wt hit
  rcases mem_union.mp h with h|h
  · rw [ite_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_left h]; exact le_add_of_nonneg_left (by positivity)

structure Patterns (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)) (T r σ K : ℝ) where
  isolated : Cover P r σ K 13
  curve : Cover P r σ K 10
  surface : Cover P r σ K 7
  covers : ∀ p ∈ P, ∀ B ∈ cube 16 ⌊r⌋₊, B ≠ 0 →
    let S := (X p).filter fun x => B ∈ A x
    (S.Nonempty → B ∈ isolated.E ∪ isolated.F p) ∧
    (lineWitness S → B ∈ curve.E ∪ curve.F p) ∧
    (planeWitness S → B ∈ surface.E ∪ surface.F p)

def strata {P : Finset ℕ} {X : (p : ℕ) → Finset (Flag p)} {T r σ K : ℝ}
    (c : Patterns P X T r σ K) (ht : 1 ≤ T) (hr : 0 ≤ r) (hk : 81 ≤ K)
    (hp : ∀ p ∈ P, p.Prime ∧ r < p ∧ (p : ℝ) < 2*T) : Strata P X T r σ K where
  isolated := c.isolated
  curve := c.curve
  surface := c.surface
  local_bound := by
    intro p h B hb
    let _ : Fact p.Prime := ⟨(hp p h).1⟩
    have hpt : (p : ℝ) + 1 ≤ 3*T := by linarith [(hp p h).2.2]
    have hk' : 0 ≤ K := by linarith
    have ht' : 0 ≤ T := by linarith
    have h₀ := wt_nonneg c.isolated p B
    have h₁ := wt_nonneg c.curve p B
    have h₂ := wt_nonneg c.surface p B
    have h₃ : 0 ≤ hit {0} B := by unfold hit; positivity
    have right (a : ℝ) (ha : (count (X p) B : ℝ) ≤ 81*a)
        (h' : a ≤ c.isolated.wt p B + T*c.curve.wt p B +
          T^2*c.surface.wt p B + T^4*hit {0} B) : (count (X p) B : ℝ) ≤
          K*(c.isolated.wt p B + T*c.curve.wt p B + T^2*c.surface.wt p B + T^4*hit {0} B) :=
      ha.trans ((mul_le_mul_of_nonneg_left h' (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hk (by positivity)))
    by_cases hz : B = 0
    · apply right (T^4)
      · have hh : count (X p) B ≤ (p+1)^4 := by
          rw [← card_flags (p := p)]
          exact card_le_univ _
        have hh' : (count (X p) B : ℝ) ≤ ((p : ℝ)+1)^4 := by exact_mod_cast hh
        exact hh'.trans ((pow_le_pow_left₀ (by positivity) hpt 4).trans_eq (by ring))
      · simp only [hit,hz,mem_singleton,ite_true,mul_one]
        exact le_add_of_nonneg_left (by rw [← hz]; positivity)
    obtain ⟨hI,hC,hS⟩ := c.covers p h B hb hz
    by_cases hsurface : 16*(p+1) < count (X p) B
    · have hw := wt_one c.surface (hS (plane_of_card _ hsurface))
      apply right (T^2)
      · have hh := flags_bound B (X p) (small_nonzero (hp p h).2.1 B hb hz hr)
        have hh' : (count (X p) B : ℝ) ≤ 6*((p : ℝ)+1)^2 := by exact_mod_cast hh
        apply hh'.trans
        nlinarith [pow_le_pow_left₀ (by positivity) hpt 2,sq_nonneg T]
      · apply le_add_of_le_of_nonneg _ (by positivity)
        exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hw)
    by_cases hcurve : 16 < count (X p) B
    · have hw := wt_one c.curve (hC (line_of_card _ hcurve))
      apply right T
      · have hh : (count (X p) B : ℝ) ≤ 16*((p : ℝ)+1) := by exact_mod_cast le_of_not_gt hsurface
        linarith
      · apply le_add_of_le_of_nonneg _ (by positivity)
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact le_add_of_nonneg_of_le h₀ (le_mul_of_one_le_right ht' hw)
    by_cases hi : count (X p) B = 0
    · rw [hi,Nat.cast_zero]; positivity
    · have hw := wt_one c.isolated (hI (card_pos.mp (Nat.pos_of_ne_zero hi)))
      apply right 1
      · have hh : (count (X p) B : ℝ) ≤ 16 := by exact_mod_cast le_of_not_gt hcurve
        linarith
      · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg hw (by positivity)) (by positivity)) (by positivity)


/-- The full small-box input to dyadic summation from three bounded
supports of configurations of one, three, and four flags. -/
theorem from_patterns (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    {H β K : ℝ} (hh : 1 < H) (hb : 0 < β) (hk : 81 ≤ K) (hp : ∀ p ∈ P, p.Prime)
    (w : ∀ T : ℝ, H^β ≤ T → T ≤ H^((1499 : ℝ)/1000) →
      ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) →
      Nonempty (Patterns Q X T (T^((1 : ℝ)/3+1/35976)) (1/35976) K)) :
    Incidence1499 P X H β (K*(9*K+2)) := by
  apply incidence1499 P X hh.le hb (by linarith)
  intro T h₁ h₂ Q hQ hq
  obtain ⟨s⟩ := w T h₁ h₂ Q hQ hq
  have ht := (Real.one_lt_rpow hh hb).trans_le h₁
  have ht' : 0 < T := by linarith
  refine ⟨strata s ht.le (by positivity) hk ?_⟩
  intro p h
  refine ⟨hp p (hQ h),lt_of_lt_of_le ?_ (hq p h).1,(hq p h).2⟩
  exact (Real.rpow_lt_rpow_of_exponent_lt ht (by norm_num :
      (1:ℝ)/3+1/35976 < 1)).trans_eq (Real.rpow_one T)

/-- A finite bound for the full lattice sum over the actual projective
flags, conditional on the three weighted supports in Patterns. -/
theorem through_patterns (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    {H C β τ K : ℝ} (hh : 1 < H) (hc : 1 ≤ C) (hb : 0 < β) (ht : 0 ≤ τ)
    (hk : 81 ≤ K) (hcost : 128 * τ ≤ β/17988) (hp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (w : ∀ T : ℝ, H^β ≤ T → T ≤ H^((1499 : ℝ)/1000) →
      ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) →
      Nonempty (Patterns Q X T (T^((1 : ℝ)/3+1/35976)) (1/35976) K)) :
    (∑ p ∈ P, ∑ x ∈ X p, (N (L x) (C * H^((1 : ℝ)/2+4*τ)) : ℝ)) / H^8 ≤
      transferenceConstant C (K*(9*K+2)) * H^(-β/35976) := by
  have hk' : 0 ≤ K := by linarith
  exact through1499 P X hh.le hc (by positivity) hb ht hcost hP
    (from_patterns P X hh hb hk hp w)

end
end TwoMarked.Incidence
#print axioms TwoMarked.Incidence.through_patterns

