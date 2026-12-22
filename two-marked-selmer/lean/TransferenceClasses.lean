import TransferenceBridge
import GlueOrbit

/-! # Selecting one tensor per strict pair, including the opposite endpoint

Count failures by *rational* orbit. All integral representatives of a
fixed rational orbit may need to be discarded if even one of them
belongs to an exceptional integral orbit. This does not cost a
multiplicity factor when strict classes inject into rational orbits.
-/

noncomputable section
namespace TwoMarked.Moving

open TwoMarked.Orbit TwoMarked.Flags TwoMarked.Glue Filter Topology Finset
open scoped Classical

/-- Four integral matrices with signed determinant product positive. -/
def changeAt (p : ℕ) (A B : Mat ℤ) : Prop :=
  ∃ g : Fin 4 → Orbit.Small ℤ,
    (∀ i, |(g i).det| = p) ∧ factor g = (p:ℤ)^4 ∧ transform g A = (p:ℤ)^2 • B

theorem changeAt.rational {p : ℕ} {A B : Mat ℤ} (h : changeAt p A B) (hp : p ≠ 0) :
    forget (integralOrbit B) = forget (integralOrbit A) := by
  obtain ⟨g,_,hf,he⟩ := h
  let φ := Int.castRingHom ℚ
  let G (i) := φ.mapMatrix (g i)
  let c : Fin 4 → ℚ := ![((p:ℚ)^2)⁻¹,1,1,1]
  have hm : factor G = (p:ℚ)^4 := by
    have ha := congrArg φ hf
    simpa only [factor, G, map_mul, RingHom.map_det, map_pow, map_natCast] using ha
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  have hv : factor (fun i => c i • G i) = 1 := by
    rw [factor]
    simp [c]
    calc
      _ = ((p:ℚ)^2)⁻¹ ^ 2 * factor G := by unfold factor; ring
      _ = _ := by rw [hm]; field_simp
  let v : G' ℚ := ⟨_,hv⟩
  apply rationalOrbit_eq.mpr
  refine ⟨project v, ?_⟩
  have ht : transform G (rationalize A) = (p:ℚ)^2 • rationalize B := by
    rw [show transform G (rationalize A) = φ.mapMatrix (transform g A) from
      (map_transform φ g A).symm, he]
    ext i j
    change (((p:ℤ)^2 * B i j : ℤ) : ℚ) = (p:ℚ)^2 * (B i j : ℚ)
    push_cast
    rfl
  change transform (fun i => c i • G i) (rationalize A) = _
  rw [transform_smul, ht, show (∏ i, c i) = ((p:ℚ)^2)⁻¹ by simp [c, Fin.prod_univ_four],
    inv_smul_smul₀ (pow_ne_zero 2 hp')]

theorem changeAt.replace {p : ℕ} {A B C : Mat ℤ}
    (h : changeAt p A B) (hB : integralOrbit C = integralOrbit B) : changeAt p A C := by
  obtain ⟨g,hd,hf,he⟩ := h
  obtain ⟨u,rfl⟩ := integralOrbit_eq.mp hB
  obtain ⟨w,rfl⟩ := project_surjective u
  refine ⟨w.val * g, ?_, ?_, ?_⟩
  · intro i
    have hw : |(w.val i).det| = 1 := Int.isUnit_iff_abs_eq.mp (w.isUnit_det i)
    rw [Pi.mul_apply, Matrix.det_mul, abs_mul, hw, one_mul, hd]
  · rw [factor_mul, w.property, one_mul, hf]
  · rw [transform_mul, he, project_smul, G'.smul_def]
    simp only [transform, Matrix.mul_smul, Matrix.smul_mul]

variable {q : ℕ} [Fact q.Prime]

def allPairs (hq : 101 ≤ q) (F : ℕ → Finset Label) (N : ℕ) : Finset StrictPair :=
  (F N).sigma (classes hq)

theorem short_subset (hq : 101 ≤ q) (F : ℕ → Finset Label) (N : ℕ) :
    shortPairs hq F N ⊆ allPairs hq F N := by
  intro x hx
  obtain ⟨h,hx'⟩ := mem_sigma.mp hx
  exact mem_sigma.mpr ⟨(mem_filter.mp h).1,hx'⟩

attribute [local irreducible] endpointDisc

def Suitable (C τ : ℝ) (N : ℕ) (x : StrictPair) (B : Mat ℤ) : Prop :=
  (∀ i j, |(B i j : ℝ)| ≤ radius C τ N) ∧
  (∀ p, square N x.1 p → ¬ p ∣ (model x.1).c₄.natAbs) ∧
  (Flags.size N^(12 - (1:ℝ)/7/100) ≤ |endpointDisc B| →
    ∀ p ∈ primes N, square N x.1 p → ∃ B' : Mat ℤ, changeAt p B B')

/-- Geometric inputs on all strict classes, before any restriction to
the short-prime range. The error term counts integral orbits. It is
independent of the total number of strict classes over each label.
The target of the change in Suitable is allowed to be arbitrarily large. -/
structure OrbitSelection (hq : 101 ≤ q) (F : ℕ → Finset Label) (C τ : ℝ) where
  initial : StrictPair → Mat ℤ
  distinct : ∀ᶠ N in atTop, Set.InjOn (fun x => forget (integralOrbit (initial x)))
    (allPairs hq F N)
  bad : ℕ → Finset IntegralOrbit
  exceptional : ∃ D ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
    ((bad N).card : ℝ) ≤ D * (Nat.nthRoot 12 N : ℝ)^(8-ε)
  choose : ∀ᶠ N in atTop, ∀ x ∈ allPairs hq F N, ∀ o : IntegralOrbit,
    forget o = forget (integralOrbit (initial x)) → o ∉ bad N →
      ∃ B, integralOrbit B = o ∧ Suitable C τ N x B

variable {hq : 101 ≤ q} {F : ℕ → Finset Label} {C τ : ℝ}

namespace OrbitSelection

variable (s : OrbitSelection hq F C τ)

def key (x : StrictPair) := forget (integralOrbit (s.initial x))

def kept (N : ℕ) := (shortPairs hq F N).filter fun x => s.key x ∉ (s.bad N).image forget

theorem admissible {N : ℕ} {x : StrictPair} (hx : x ∈ s.kept N) :
    x ∈ allPairs hq F N ∧ ∀ o, forget o = s.key x → o ∉ s.bad N := by
  obtain ⟨h,he⟩ := mem_filter.mp hx
  exact ⟨short_subset hq F N h, fun o ho hbad => he (mem_image.mpr ⟨o,hbad,ho⟩)⟩

theorem loss :
    Tendsto (fun N => (((shortPairs hq F N \ s.kept N).card : ℝ) /
      (Nat.nthRoot 12 N : ℝ)^8)) atTop (𝓝 0) := by
  obtain ⟨D,ε,hε,hbad⟩ := s.exceptional
  have ht := ((tendsto_rpow_neg_atTop hε).comp
    (tendsto_natCast_atTop_atTop.comp Frequency.root_atTop)).const_mul D
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [s.distinct, hbad, Frequency.root_atTop.eventually (eventually_gt_atTop 0)]
    with N hd hb hN
  have h : (shortPairs hq F N \ s.kept N).card ≤ (s.bad N).card := by
    refine le_trans ?_ (card_image_le (f := forget) (s := s.bad N))
    apply card_le_card_of_injOn s.key
    · intro x hx
      obtain ⟨h,h'⟩ := mem_sdiff.mp hx
      by_contra hno
      exact h' (mem_filter.mpr ⟨h,hno⟩)
    · intro x hx y hy e
      exact hd (short_subset hq F N (mem_sdiff.mp hx).1)
        (short_subset hq F N (mem_sdiff.mp hy).1) e
  let r : ℝ := Nat.nthRoot 12 N
  have hr : 0 < r := by unfold r; exact_mod_cast hN
  change _ ≤ D * r^(-ε)
  apply (div_le_iff₀ (by positivity : 0 < r^8)).mpr
  refine ((Nat.cast_le.mpr h).trans hb).trans_eq ?_
  change D * r^((8:ℝ)-ε) = _
  rw [show (8:ℝ)-ε = -ε+↑(8:ℕ) by norm_num; ring, Real.rpow_add hr, Real.rpow_natCast,
    mul_assoc]



def selected (N : ℕ) (x : StrictPair) : Mat ℤ :=
  if h : ∃ B, integralOrbit B = integralOrbit (s.initial x) ∧ Suitable C τ N x B then
    h.choose else 0

theorem selected_spec : ∀ᶠ N in atTop, ∀ x ∈ s.kept N,
    integralOrbit (s.selected N x) = integralOrbit (s.initial x) ∧
      Suitable C τ N x (s.selected N x) := by
  filter_upwards [s.choose] with N hs
  intro x hx
  obtain ⟨ha,hb⟩ := s.admissible hx
  have h := hs x ha _ rfl (hb _ rfl)
  rw [selected, dite_eq_left h]
  exact h.choose_spec

def flags : FlagSelection hq F C τ where
  kept := s.kept
  keep := Eventually.of_forall fun _ => filter_subset _ _
  discard := s.loss
  rep := s.selected
  unique := by
    filter_upwards [s.selected_spec, s.distinct] with N hs hd
    intro x hx y hy h
    have ho : integralOrbit (s.initial x) = integralOrbit (s.initial y) := by
      rw [← (hs x hx).1, ← (hs y hy).1, h]
    exact hd (s.admissible hx).1 (s.admissible hy).1 (congrArg forget ho)
  bound := s.selected_spec.mono fun _ h x hx => (h x hx).2.1
  nodal := s.selected_spec.mono fun _ h x hx => (h x hx).2.2.1
  opposite := by
    filter_upwards [s.selected_spec,s.choose] with N hs hc
    intro x hx hΔ p hp he
    have h := hs x hx
    obtain ⟨A,ha⟩ := h.2.2.2 hΔ p hp he
    have hA : forget (integralOrbit A) = s.key x :=
      (ha.rational he.1.ne_zero).trans (congrArg forget h.1)
    have hx' := s.admissible hx
    obtain ⟨B,hB,hb⟩ := hc x hx'.1 _ hA (hx'.2 _ hA)
    obtain ⟨g,hd,_,ht⟩ := ha.replace hB
    exact ⟨g,B,hd,ht,hb.1⟩

end OrbitSelection
end TwoMarked.Moving

#print axioms TwoMarked.Moving.OrbitSelection.flags

