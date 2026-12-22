import GeometricSieveNormalization
import Transference

/-! # Integer points from the transcendence degree of coordinate germs

A family is small if O((r+1)^d) points meet its radius-r integral cube.
If the family is not small, an ultrafilter on it can avoid every small
set. The coordinate germs at this ultrafilter give a field-valued point.
If these coordinates have transcendence degree at most d, integral
linear normalization supplies finitely many monic equations, hence a
small set in the ultrafilter. This works with arbitrary witnesses,
without a fixed choice of a rational chart. -/
noncomputable section
open Filter Finset Polynomial
open scoped Classical
namespace TwoMarked.Incidence.Dimension
open Transference GeometricSieve
variable {d k n : ℕ}

def inBox (s : Set (Vec n)) (r : ℕ) := (cube n r).filter (· ∈ s)

lemma mem_inBox {s : Set (Vec n)} {r : ℕ} {x : Vec n} :
    x ∈ inBox s r ↔ x ∈ cube n r ∧ x ∈ s := mem_filter

def Small (d : ℕ) (s : Set (Vec n)) : Prop :=
  ∃ C : ℕ, ∀ r, (inBox s r).card ≤ C * (r+1)^d

lemma monic_small (b : Fin d → Fin n → ℤ) (z : Fin k → Fin n → ℤ)
    (P : Fin k → (MvPolynomial (Fin d) ℤ)[X])
    (hi : Function.Injective (fun x => (coords b x, coords z x)))
    (hm : ∀ i, (P i).Monic) :
    Small d {x | ∀ i, MvPolynomial.eval x (liftEquation b (z i) (P i)) = 0} := by
  let D := ∏ i, (P i).natDegree
  let L := univ.sup (fun i => ∑ j, (b i j).natAbs)
  refine ⟨D * (2*L+1)^d,fun r => ?_⟩
  let s := inBox {x | ∀ i, MvPolynomial.eval x (liftEquation b (z i) (P i)) = 0} r
  have hb : ∀ x ∈ s, coords b x ∈ cube d (L*r) := by
    intro x hx
    have hu : ∀ j, (x j).natAbs ≤ r := by
      intro j
      have := mem_cube.mp (mem_inBox.mp hx).1 j
      omega
    refine mem_cube.mpr (fun i => ?_)
    have hv : (coords b x i).natAbs ≤ L*r :=
      (coordsBound b r hu i).trans (Nat.mul_le_mul_right r (le_sup (f:=fun i => ∑ j, (b i j).natAbs) (mem_univ i)))
    omega
  have hf (y : Vec d) : (s.filter (fun x => coords b x = y)).card ≤ D := by
    let f := fun i => (P i).map (MvPolynomial.eval y)
    let rts := fun i => (f i).roots.toFinset
    have he (i) : (rts i).card ≤ (P i).natDegree := by
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
    have hcard : (Fintype.piFinset rts).card ≤ D := by
      rw [Fintype.card_piFinset]
      exact prod_le_prod fun i _ => he i
    refine le_trans (card_le_card_of_injOn (coords z) ?_ ?_) hcard
    · intro x hx
      obtain ⟨hs,hc⟩ := mem_filter.mp hx
      apply Fintype.mem_piFinset.mpr
      intro i
      have hz := (mem_inBox.mp hs).2 i
      rw [eval_liftEquation b z i,hc] at hz
      exact Multiset.mem_toFinset.mpr ((mem_roots ((hm i).map _).ne_zero).mpr hz)
    · intro x hx x' hx' he
      exact hi (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm) he)
  refine (card_le_mul_card_image_of_maps_to hb D (fun y _ => hf y)).trans ?_
  rw [card_cube, mul_assoc D,← mul_pow]
  exact Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by nlinarith) d)

lemma Small.mono {s t : Set (Vec n)} (h : Small d t) (hst : s ⊆ t) : Small d s := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun r => (card_le_card (monotone_filter_right _ (fun x _ hx => hst hx))).trans (hC r)⟩

lemma Small.empty : Small d (∅ : Set (Vec n)) := by
  exact ⟨0,by simp [inBox]⟩

lemma Small.union {s t : Set (Vec n)} (hs : Small d s) (ht : Small d t) : Small d (s ∪ t) := by
  obtain ⟨C,hC⟩ := hs
  obtain ⟨D,hD⟩ := ht
  refine ⟨C+D,fun r => ?_⟩
  rw [add_mul]
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add (hC r) (hD r)))
  intro x hx
  obtain ⟨h,hx⟩ := mem_inBox.mp hx
  exact mem_union.mpr (hx.imp (fun h' => mem_inBox.mpr ⟨h,h'⟩)
    (fun h' => mem_inBox.mpr ⟨h,h'⟩))

def generic (d : ℕ) (s : Set (Vec n)) : Filter (Vec n) where
  sets := {t | Small d (s \ t)}
  univ_sets := by simp [Small.empty]
  sets_of_superset := fun h hi => Small.mono h (Set.sdiff_subset_sdiff_right hi)
  inter_sets := fun h h' => by
    simp only [Set.mem_ofPred_eq,Set.sdiff_inter]
    exact Small.union h h'

lemma generic_small {s : Set (Vec n)}
    (h : ∀ u : Ultrafilter (Vec n), (∀ᶠ x in (u : Filter (Vec n)), x ∈ s) →
      ∃ t : Set (Vec n), Small d t ∧ t ∈ (u : Filter (Vec n))) : Small d s := by
  by_contra hn
  have : NeBot (generic d s) := by
    refine ⟨fun he => ?_⟩
    have h₀ : ∅ ∈ generic d s := by rw [he]; exact mem_bot
    change Small d (s \ ∅) at h₀
    exact hn (by simpa using h₀)
  let u := Ultrafilter.of (generic d s)
  have hu : (u : Filter (Vec n)) ≤ generic d s := Ultrafilter.of_le _
  have hs : s ∈ (u : Filter (Vec n)) := hu (by change Small d (s \ s); simp [Small.empty])
  obtain ⟨t,ht,hmem⟩ := h u hs
  have hc : tᶜ ∈ (u : Filter (Vec n)) := hu (by
    change Small d (s \ tᶜ)
    exact ht.mono (by intro x hx; exact not_not.mp hx.2))
  exact empty_notMem (u : Filter (Vec n)) (by simpa using inter_mem hmem hc)

variable {α K : Type} [Field K] [CharZero K]
abbrev Ultra (u : Ultrafilter α) (K : Type) := Germ (u : Filter α) K

scoped instance ultraCharZero (u : Ultrafilter α) : CharZero (Ultra u K) := by
  have he (n : ℕ) : (n : Ultra u K) = ↑(fun _ : α => (n : K)) := by
    rw [← map_natCast (Germ.coeRingHom (R:=K) (u:Filter α))]
    rfl
  exact ⟨fun n m h => by
    rw [he,he] at h
    exact Nat.cast_injective (R:=K) (Germ.coe_eq.mp h).exists.choose_spec⟩

open MvPolynomial

lemma trdeg_eval (z : Fin n → K) :
    Algebra.trdeg ℤ (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker (MvPolynomial.aeval (R:=ℤ) z).toRingHom) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) := by
  let S := IntermediateField.adjoin ℚ (Set.range z)
  let f : Fin n → S := fun i => ⟨z i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  let ψ := (MvPolynomial.aeval (R:=ℤ) f).toRingHom
  have he : S.val.toRingHom.comp ψ = (MvPolynomial.aeval (R:=ℤ) z).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
    intro i
    simp [ψ,f]
  have he' : RingHom.ker (MvPolynomial.aeval (R:=ℤ) z).toRingHom = RingHom.ker ψ := by
    rw [← he]
    ext p
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ S.val.injective]
  rw [he']
  let φ : (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker ψ) →ₐ[ℤ] S :=
    { ψ.kerLift with
      commutes' := fun x => by
        rw [← @Int.cast_id x, map_intCast, map_intCast]
        exact map_intCast ψ.kerLift x }
  refine (trdeg_le_of_injective φ (RingHom.kerLift_injective ψ)).trans_eq ?_
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  rw [← trdeg_add_eq ℤ ℚ, trdeg_eq_zero (R:=ℤ) (A:=ℚ),zero_add]

def point (K : Type) [Field K] (u : Ultrafilter (Vec n)) : Fin n → Ultra u K :=
  fun i => ↑(fun x : Vec n => (x i : K))

lemma vanish {u : Ultrafilter (Vec n)} {P : MvPolynomial (Fin n) ℤ}
    (h : P ∈ RingHom.ker (MvPolynomial.aeval (R:=ℤ) (point K u)).toRingHom) :
    ∀ᶠ x in (u : Filter (Vec n)), MvPolynomial.eval x P = 0 := by
  let e := Germ.coeRingHom (R:=K) (u : Filter (Vec n))
  let ψ : MvPolynomial (Fin n) ℤ →+* (Vec n → K) :=
    RingHom.pi fun x => (Int.castRingHom K).comp (MvPolynomial.eval x)
  have he : (MvPolynomial.aeval (R:=ℤ) (point K u)).toRingHom = e.comp ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
    intro i
    rw [RingHom.comp_apply]
    have hi : ψ (MvPolynomial.X i) = (fun x : Vec n => (x i : K)) := by
      funext x
      simp [ψ]
    rw [hi]
    exact MvPolynomial.aeval_X _ _
  rw [RingHom.mem_ker,he,RingHom.comp_apply,← map_zero e] at h
  exact (Germ.coe_eq.mp h).mono fun x hx =>
    (Int.cast_eq_zero (α:=K)).mp (show (MvPolynomial.eval x P : K) = 0 from hx)

theorem small_of_trdeg (K : Type) [Field K] [CharZero K] {s : Set (Vec (d+k))}
    (h : ∀ u : Ultrafilter (Vec (d+k)), (∀ᶠ x in (u : Filter (Vec (d+k))), x ∈ s) →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (point K u))) ≤ d) :
    Small d s := by
  apply generic_small
  intro u hu
  obtain ⟨b,z,P,hi,hm,hp⟩ := linearNormalization (d:=d) (k:=k) _
    ((trdeg_eval (point K u)).trans (h u hu))
  exact ⟨_,monic_small b z P hi hm,eventually_all.mpr fun i => vanish (hp i)⟩

end TwoMarked.Incidence.Dimension
#print axioms TwoMarked.Incidence.Dimension.small_of_trdeg
