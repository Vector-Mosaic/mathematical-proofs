import FieldTail

/-!
# The two multiplication forms determine the field and the ideal up to homothety

In an ideal basis the symmetric pencil records the two coordinates of
xy/δ modulo the rational line. Its simultaneous self-adjoint endomorphisms
recover the field. We do not assume a converse parametrization of pencils.
-/

noncomputable section
namespace TwoMarked.FieldTail
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

abbrev Pair := ℚ × ℚ

/-- Coordinates modulo the line ℚδ. -/
structure Projection (K : Type*) [Field K] [Algebra ℚ K] where
  p : K →ₗ[ℚ] Pair
  δ : K
  nonzero : δ ≠ 0
  ker : ∀ x, p x = 0 ↔ ∃ r : ℚ, x = r • δ

private theorem not_spanned (hK : 3 ≤ Module.finrank ℚ K) (x : K) :
    ¬ (∀ y : K, ∃ r s : ℚ, r • x + s • (1:K) = y) := by
  intro h
  have ht : Submodule.span ℚ ({x,1} : Set K) = ⊤ :=
    top_unique (fun y _ => Submodule.mem_span_pair.mpr (h y))
  have f := finrank_span_le_card (R := ℚ) ({x,1} : Set K)
  rw [ht, finrank_top, Set.toFinset_insert, Set.toFinset_singleton] at f
  have g := Finset.card_insert_le x ({1} : Finset K)
  rw [Finset.card_singleton] at g
  omega

theorem selfAdjoint (P : Projection K) (hK : 3 ≤ Module.finrank ℚ K)
    (T : K → K) (hT : ∀ x y, P.p (T x * y) = P.p (x * T y)) (x : K) :
    T x = x * T 1 := by
  have step (u : K) : ∃ r : ℚ, T u = u * T 1 + r • P.δ := by
    obtain ⟨r,hr⟩ := (P.ker (T u - u*T 1)).mp (by
      rw [map_sub, sub_eq_zero]
      simpa only [mul_one] using hT u 1)
    exact ⟨r, (sub_eq_iff_eq_add'.mp hr)⟩
  obtain ⟨r,hr⟩ := step x
  by_cases h : r = 0
  · simpa [h] using hr
  exfalso
  apply not_spanned hK x
  intro y
  obtain ⟨s,hs⟩ := step y
  obtain ⟨t,ht⟩ := (P.ker (T x*y - x*T y)).mp (by rw [map_sub, hT, sub_self])
  rw [hr,hs] at ht
  simp only [Algebra.smul_def] at ht
  refine ⟨s/r,t/r,?_⟩
  simp only [Algebra.smul_def, map_div₀, mul_one]
  have hz : algebraMap ℚ K r ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr h
  apply mul_right_cancel₀ P.nonzero
  field_simp
  linear_combination -ht

/-- No change compatible with both coordinates can fail to respect
field multiplication after scaling to fix one. -/
theorem recover (P : Projection K) (Q : Projection L)
    (hL : 3 ≤ Module.finrank ℚ L) (φ : K ≃ₗ[ℚ] L)
    (hφ : ∀ x y, P.p (x*y) = Q.p (φ x * φ y)) :
    ∃ (σ : K ≃ₐ[ℚ] L) (w : L), w ≠ 0 ∧ ∀ x, φ x = w * σ x := by
  have hw : φ 1 ≠ 0 := by simp
  have compat (x y : K) : φ (x*y) * φ 1 = φ y * φ x := by
    let T (z : L) := φ (x * φ.symm z)
    have ht (a b : L) : Q.p (T a*b) = Q.p (a*T b) := by
      obtain ⟨u,rfl⟩ := φ.surjective a
      obtain ⟨v,rfl⟩ := φ.surjective b
      simp only [T, φ.symm_apply_apply, ← hφ]
      congr 1
      ring
    have f := selfAdjoint Q hL T ht (φ 1)
    have g := selfAdjoint Q hL T ht (φ y)
    simp only [T,φ.symm_apply_apply,mul_one] at f g
    rw [g, f]
    ring
  let f := (LinearMap.mulLeft ℚ ((φ 1)⁻¹)).comp φ.toLinearMap
  have hf : Function.Bijective f := by
    exact (show Function.Bijective (fun z : L => (φ 1)⁻¹ * z) from
      ⟨fun _ _ h => mul_left_cancel₀ (inv_ne_zero hw) h,
        fun y => ⟨φ 1*y,by simp [hw]⟩⟩).comp φ.bijective
  let l := LinearEquiv.ofBijective f hf
  have eq (x : K) : l x = (φ 1)⁻¹ * φ x := rfl
  have ho : l 1 = 1 := by rw [eq, inv_mul_cancel₀ hw]
  have hm (x y : K) : l (x*y) = l x*l y := by
    rw [eq, eq, eq]
    field_simp
    linear_combination compat x y
  refine ⟨AlgEquiv.ofLinearEquiv l ho hm, φ 1, hw, fun x => ?_⟩
  change φ x = φ 1 * l x
  rw [eq, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]

/-- The three shear parameters add shorter basis vectors to longer ones. -/
def moved (b : Module.Basis (Fin 3) ℚ K) (u : Shear) : Fin 3 → K :=
  ![b 0, b 1 + u.1 • b 0, b 2 + u.2.1 • b 0 + u.2.2 • b 1]

lemma moved_span (R : Type*) [Ring R] [Module R K]
    (b : Module.Basis (Fin 3) ℚ K) (u : Shear) :
    Submodule.span R (Set.range (moved b u)) = Submodule.span R (Set.range b) := by
  let U := Submodule.span R (Set.range (moved b u))
  let V := Submodule.span R (Set.range b)
  have hc (i) : b i ∈ V := Submodule.subset_span (Set.mem_range_self _)
  have hd (i) : moved b u i ∈ U := Submodule.subset_span (Set.mem_range_self _)
  have h0 : b 0 ∈ U := hd 0
  have h1 : b 1 ∈ U := by
    have h : b 1 + u.1 • b 0 ∈ U := hd 1
    simpa using U.sub_mem h (U.toAddSubgroup.nsmul_mem h0 u.1)
  have h2 : b 2 ∈ U := by
    have h : b 2 + u.2.1 • b 0 + u.2.2 • b 1 ∈ U := hd 2
    simpa using U.sub_mem (U.sub_mem h (U.toAddSubgroup.nsmul_mem h1 u.2.2))
      (U.toAddSubgroup.nsmul_mem h0 u.2.1)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hc 0
    · exact V.add_mem (hc 1) (V.toAddSubgroup.nsmul_mem (hc 0) u.1)
    · exact V.add_mem (V.add_mem (hc 2) (V.toAddSubgroup.nsmul_mem (hc 0) u.2.1))
        (V.toAddSubgroup.nsmul_mem (hc 1) u.2.2)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

def shearBasis (b : Module.Basis (Fin 3) ℚ K) (u : Shear) : Module.Basis (Fin 3) ℚ K :=
  basisOfTopLeSpanOfCardEqFinrank (moved b u) (by rw [moved_span,b.span_eq])
    (Module.finrank_eq_card_basis b).symm

lemma shearBasis_coe (b : Module.Basis (Fin 3) ℚ K) (u : Shear) :
    ⇑(shearBasis b u) = moved b u :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

/-- Equality of two multiplication tables determines a homothety
carrying the first basis onto the second. -/
theorem recover_basis (P : Projection K) (Q : Projection L)
    (b : Module.Basis (Fin 3) ℚ K) (c : Module.Basis (Fin 3) ℚ L)
    (heq : ∀ i j, P.p (b i * b j) = Q.p (c i * c j)) :
    ∃ (σ : K ≃ₐ[ℚ] L) (w : L), w ≠ 0 ∧ ∀ i, c i = w * σ (b i) := by
  let φ := b.equiv c (Equiv.refl _)
  have hf (i : Fin 3) : φ (b i) = c i := Module.Basis.equiv_apply .. 
  have hφ (x y : K) : P.p (x*y) = Q.p (φ x * φ y) := by
    have aux (x : K) (h : ∀ j, P.p (x*b j) = Q.p (φ x * φ (b j))) (z : K) :
        P.p (x*z) = Q.p (φ x * φ z) := by
      have hh : P.p.comp (LinearMap.mulLeft ℚ x) =
          Q.p.comp ((LinearMap.mulLeft ℚ (φ x)).comp φ.toLinearMap) :=
        b.ext h
      exact DFunLike.congr_fun hh z
    rw [mul_comm x y,mul_comm (φ x)]
    apply aux
    intro j
    rw [mul_comm y,mul_comm (φ y)]
    apply aux
    intro i
    rw [hf,hf]
    exact heq j i
  obtain ⟨σ,w,hw,h⟩ := recover P Q (by rw [Module.finrank_eq_card_basis c]; simp) φ hφ
  exact ⟨σ,w,hw,fun i => (hf i).symm.trans (h _)⟩

/-- A finite-order field automorphism cannot shift one element by
a nonzero fixed vector. -/
private lemma no_shift (σ : K ≃ₐ[ℚ] K) [FiniteDimensional ℚ K]
    (x y : K) (hx : σ x = x+y) (hy : σ y = y) : y = 0 := by
  obtain ⟨n, hn, hnσ⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  have h (m : ℕ) : (σ^m) x = x + m • y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_nsmul, hx,hy,add_assoc,
          add_comm y, succ_nsmul]
  have hh := h n
  rw [hnσ, AlgEquiv.one_apply] at hh
  have hz : (n:K)*y = 0 := by
    rw [← nsmul_eq_mul]
    exact (add_left_cancel (hh.symm.trans (add_zero x).symm))
  have nh : algebraMap ℚ K (n:ℚ) ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (by exact_mod_cast hn.ne')
  exact (mul_eq_zero.mp hz).resolve_left (by simpa using nh)

theorem shear_unique (b : Module.Basis (Fin 3) ℚ K) (u v : Shear)
    (σ : K ≃ₐ[ℚ] K) (w : K) (hw : w ≠ 0)
    (h : ∀ i, moved b v i = w * σ (moved b u i)) : u = v := by
  let : FiniteDimensional ℚ K := Module.Finite.of_basis b
  have h0 : b 0 = w * σ (b 0) := h 0
  have hb : b 0 ≠ 0 := b.ne_zero _
  have hm (i : Fin 3) : σ (moved b u i / b 0) = moved b v i / b 0 := by
    rw [map_div₀,h i]
    conv_rhs => rw [h0]
    exact (mul_div_mul_left _ _ hw).symm
  have hr (n : ℕ) : (n • b 0) / b 0 = (n:K) := by
    rw [nsmul_eq_mul, mul_div_cancel_right₀ _ hb]
  have h1 : σ ((b 1 + u.1 • b 0)/b 0) = (b 1 + v.1 • b 0)/b 0 := hm 1
  simp only [add_div, hr, map_add, map_natCast] at h1
  have nn := no_shift σ (b 1/b 0) ((v.1:K)-u.1)
    (by linear_combination h1) (by simp)
  have hchar (l m : ℕ) (he : (l:K) = m) : l = m := by
    have eq : algebraMap ℚ K (l:ℚ) = algebraMap ℚ K (m:ℚ) := by simpa using he
    exact_mod_cast (algebraMap ℚ K).injective eq
  have hn := hchar _ _ (sub_eq_zero.mp nn)
  rw [hn] at h1
  have h1' := add_right_cancel h1
  have h2 : σ ((b 2 + u.2.1 • b 0 + u.2.2 • b 1)/b 0) =
                 (b 2 + v.2.1 • b 0 + v.2.2 • b 1)/b 0 := hm 2
  simp only [add_div, nsmul_eq_mul, mul_div_assoc, div_self hb, mul_one,
    map_add,map_mul,map_natCast,h1'] at h2
  have h3 := no_shift σ (b 2/b 0)
    ((v.2.1:K)-u.2.1 + ((v.2.2:K)-u.2.2)*(b 1/b 0))
    (by linear_combination h2) (by simp [h1'])
  have h4 : v.2.1 • b 0 + v.2.2 • b 1 = u.2.1 • b 0 + u.2.2 • b 1 := by
    simp only [nsmul_eq_mul]
    field_simp at h3
    linear_combination h3
  have da := congrArg (b.coord 0) h4
  have db := congrArg (b.coord 1) h4
  simp only [map_add,map_nsmul,Module.Basis.coord_apply,b.repr_self,Finsupp.single_apply] at da db
  simp at da db
  exact Prod.ext hn.symm (Prod.ext da.symm db.symm)

/-- The field, a distinguished integral lattice in it (the span of
the ideal basis), and the projection modulo a prescribed line. -/
structure Frame where
  F : Type
  [field : Field F]
  [alg : Algebra ℚ F]
  p : Projection F
  b : Module.Basis (Fin 3) ℚ F

attribute [instance] Frame.field Frame.alg

namespace Frame

def lattice (r : Frame) := Submodule.span ℤ (Set.range r.b)

/-- Field isomorphism carrying the first lattice to a homothetic copy
of the second. This is the equivalence relevant to ideal classes. -/
def Related (r s : Frame) : Prop :=
  ∃ (σ : r.F ≃ₐ[ℚ] s.F) (w : s.F), w ≠ 0 ∧
    (fun x => w * σ x) '' (r.lattice : Set r.F) = (s.lattice : Set s.F)

def matrix (t : Six) : Fin 3 → Fin 3 → ℤ :=
  ![![t.1,t.2.1,t.2.2.1],![t.2.1,t.2.2.2.1,t.2.2.2.2.1],
    ![t.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2]]

def records (r : Frame) (u : Shear) (z : Pencil) : Prop :=
  ∀ i j, r.p.p (moved r.b u i * moved r.b u j) =
    ((matrix z.1 i j:ℚ),(matrix z.2 i j:ℚ))

theorem homothety {r s : Frame} {u v : Shear} {z : Pencil}
    (hr : r.records u z) (hs : s.records v z) :
    ∃ (σ : r.F ≃ₐ[ℚ] s.F) (w : s.F), w ≠ 0 ∧
       ∀ i, moved s.b v i = w * σ (moved r.b u i) := by
  have eq := recover_basis r.p s.p (shearBasis r.b u) (shearBasis s.b v) (by
    intro i j
    rw [shearBasis_coe,shearBasis_coe]
    exact (hr i j).trans (hs i j).symm)
  simpa only [shearBasis_coe] using eq

theorem same_class {r s : Frame} {u v : Shear} {z : Pencil}
    (hr : r.records u z) (hs : s.records v z) : r.Related s := by
  obtain ⟨σ,w,hw,h⟩ := homothety hr hs
  refine ⟨σ,w,hw,?_⟩
  let f := (LinearMap.mulLeft ℤ w).comp (σ.toLinearMap.restrictScalars ℤ)
  have eq : f ∘ moved r.b u = moved s.b v := funext fun i => (h i).symm
  have heq : Submodule.map f r.lattice = s.lattice := by
    rw [lattice,lattice,← moved_span ℤ r.b u,← moved_span ℤ s.b v,
        Submodule.map_span,← Set.range_comp,eq]
  exact congrArg (fun M : Submodule ℤ s.F => (M : Set s.F)) heq

theorem same_shear {r : Frame} {u v : Shear} {z : Pencil}
    (hr : r.records u z) (hs : r.records v z) : u = v := by
  obtain ⟨σ,w,hw,h⟩ := homothety hr hs
  exact shear_unique r.b u v σ w hw h

end Frame

/-- Actual entries of the multiplication table in the two projected
ring coordinates suffice. Injectivity of the encoding is a conclusion. -/
theorem frame_count {K Y : ℝ} (s : Shape K Y) (hk : 0 < K) (hy : 0 < Y)
    {ι : Type*} (S : Finset ι) (r : ι → Frame)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, (r i).Related (r j) → i = j)
    (hbox : ∀ i ∈ S, ∀ u ∈ s.shifts, ∃ z ∈ s.forms, (r i).records u z) :
    (S.card : ℝ) ≤ 3^12*K^7*Y := by
  let encode (t : ι × Shear) :=
    if h : t ∈ S ×ˢ s.shifts then
      (hbox t.1 (Finset.mem_product.mp h).1 t.2 (Finset.mem_product.mp h).2).choose
    else (0 : Pencil)
  have good (t : ι × Shear) (ht : t ∈ S ×ˢ s.shifts) :
      encode t ∈ s.forms ∧ (r t.1).records t.2 (encode t) := by
    rw [show encode t = _ from dite_eq_left ht]
    exact (hbox _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2).choose_spec
  refine s.count S hk hy encode (fun t ht => (good _ ht).1) ?_
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj e
  have h := (good (i,u) hi).2
  have g := (good (j,v) hj).2
  rw [e] at h
  have eq := hdist i (Finset.mem_product.mp hi).1 j (Finset.mem_product.mp hj).1
    (Frame.same_class h g)
  subst j
  exact Prod.ext rfl (Frame.same_shear h g)

end TwoMarked.FieldTail
