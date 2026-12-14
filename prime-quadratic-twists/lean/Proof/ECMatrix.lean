import ECBase
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Integral Tate matrices with prescribed first level

First lift the two vectors of the chosen torsion frame. Nakayama's
lemma makes these lifts a basis of the Tate module. Each higher
projection of this one basis is a basis of the corresponding torsion
group, so the finite determinant formulas determine the integral
determinant.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Matrix
open scoped Classical WeierstrassCurve

variable {F : Type} [Field F] [deq : DecidableEq F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] {r : ℕ} [hp : Fact r.Prime]

omit hp in
private theorem level_card (hr : (r : F) ≠ 0) (k : ℕ) :
    Nat.card (TateModuleLevel r W.toAffine.Point k) = (r ^ k) ^ 2 := by
  have h := Subsingleton.elim deq (Classical.typeDecidableEq F)
  subst deq
  exact W.natCard_tateModuleLevel hr k

private abbrev Tower (r : ℕ) := TateModule r W.toAffine.Point

private theorem onto (hr : (r : F) ≠ 0) (k : ℕ) :
    Function.Surjective (TateModule.proj (p := r) (A := W.toAffine.Point) k) :=
  TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard hp.out.ne_zero (level_card W hr)) k

/-- View the first projection as taking values in E[r], removing the exponent one. -/
private def first (r : ℕ) : Tower W r →+ Tor W r where
  toFun x := ⟨TateModule.proj 1 x, by
    simpa only [pow_one] using (TateModule.proj 1 x).property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem first_onto (hr : (r : F) ≠ 0) : Function.Surjective (first W r) := by
  intro P
  obtain ⟨x,hx⟩ := onto W hr 1 ⟨P.val, by simpa only [pow_one] using P.property⟩
  exact ⟨x, Subtype.ext (congrArg Subtype.val hx :)⟩

omit [IsAlgClosed F] [W.IsElliptic] in
private theorem first_kernel (x : Tower W r) :
    first W r x = 0 ↔ ∃ y : Tower W r, x = (r : ℤ_[r]) • y := by
  have h : first W r x = 0 ↔ TateModule.proj 1 x = 0 :=
    ⟨fun hx => Subtype.ext (congrArg Subtype.val hx :),
      fun hx => Subtype.ext (congrArg Subtype.val hx :)⟩
  rw [h, TateModule.proj_eq_zero_iff, pow_one]
  simp only [Nat.cast_smul_eq_nsmul]

omit [IsAlgClosed F] [W.IsElliptic] in
private theorem first_smul (a : ℤ_[r]) (x : Tower W r) :
    first W r (a • x) = PadicInt.toZMod a • first W r x := by
  let n := (PadicInt.toZMod a).val
  have hd : (r : ℤ_[r]) ∣ a - n := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
  obtain ⟨c,hc⟩ := hd
  have h := (first_kernel W ((a - n) • x)).mpr ⟨c • x, by rw [hc, mul_smul]⟩
  rw [sub_smul, map_sub, sub_eq_zero, Nat.cast_smul_eq_nsmul, map_nsmul] at h
  exact h.trans (by rw [← Nat.cast_smul_eq_nsmul (R := ZMod r), show (n : ZMod r) = _
    from ZMod.natCast_zmod_val (PadicInt.toZMod a)])

private theorem lift_frame (hr : (r : F) ≠ 0) (e : Frame W r) :
    ∃ b : Module.Basis (Fin 2) ℤ_[r] (Tower W r),
      ∀ i, first W r (b i) = e (Pi.basisFun (ZMod r) (Fin 2) i) := by
  let a := (Pi.basisFun (ZMod r) (Fin 2)).map e
  choose v hv using fun i => first_onto W hr (a i)
  have : Module.Finite ℤ_[r] (Tower W r) :=
    TateModule.finite_of_natCard (level_card W hr)
  have hspan : ⊤ ≤ Submodule.span ℤ_[r] (Set.range v) := by
    refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[r]).symm.le ?_
    intro x _
    choose c hc using fun i =>
      ZMod.ringHom_surjective (PadicInt.toZMod (p := r)) (a.repr (first W r x) i)
    let y : Tower W r := ∑ i, c i • v i
    have hey : first W r y = first W r x := by
      unfold y
      simp only [map_sum, first_smul, hc, hv, a.sum_repr]
    obtain ⟨z,hz⟩ := (first_kernel W (x - y)).mp (by rw [map_sub, hey, sub_self])
    refine Submodule.mem_sup.mpr ⟨y, ?_, (r : ℤ_[r]) • z, ?_, by rw [← hz, add_sub_cancel]⟩
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · exact Submodule.smul_mem_smul
        (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span (by simp))
        (Submodule.mem_top : z ∈ (⊤ : Submodule ℤ_[r] (Tower W r)))
  have hdim : Fintype.card (Fin 2) = Module.finrank ℤ_[r] (Tower W r) := by
    rw [Fintype.card_fin, TateModule.finrank_eq_of_natCard (level_card W hr)]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hdim, ?_⟩
  intro i
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact hv i

/-- At every finite level the projected vectors span because projection
is onto. There are exactly as many of them as the known rank. -/
private theorem project_basis (hr : (r : F) ≠ 0)
    (b : Module.Basis (Fin 2) ℤ_[r] (Tower W r)) (k : ℕ) (hk : k ≠ 0) :
    ∃ a : Module.Basis (Fin 2) (ZMod (r ^ k)) (Tor W (r ^ k)),
      ∀ i, TateModule.proj k (b i) = a i := by
  have : Fact (1 < r ^ k) := ⟨one_lt_pow₀ hp.out.one_lt hk⟩
  let v : Fin 2 → Tor W (r ^ k) := fun i => TateModule.proj k (b i)
  have hspan : ⊤ ≤ Submodule.span (ZMod (r ^ k)) (Set.range v) := by
    intro y _
    obtain ⟨x, rfl⟩ := onto W hr k y
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [TateModule.proj_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨a⟩ := W.nonempty_basis_torsionBy (r ^ k) (by simpa using pow_ne_zero k hr)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan (Module.finrank_eq_card_basis a).symm, ?_⟩
  intro i
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

/-- In compatible bases, reducing the entries agrees with taking the
matrix of the induced endomorphism. -/
private theorem compatible_matrix {R S A C : Type} [CommRing R] [CommRing S]
    [AddCommGroup A] [AddCommGroup C] [Module R A] [Module S C]
    (π : R →+* S) (u : A →+ C) (hs : ∀ a x, u (a • x) = π a • u x)
    (b : Module.Basis (Fin 2) R A) (a : Module.Basis (Fin 2) S C)
    (hb : ∀ i, u (b i) = a i) (f : Module.End R A) (g : Module.End S C)
    (hf : ∀ x, u (f x) = g (u x)) :
    π.mapMatrix (LinearMap.toMatrix b b f) = LinearMap.toMatrix a a g := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, ← hb, ← hf]
  have he := congrArg u (b.sum_repr (f (b j)))
  simp only [map_sum, hs, hb] at he
  rw [← he]
  exact (congrFun (a.repr_sum_self (fun k => π (b.repr (f (b j)) k))) i).symm

/-- The endomorphism ring acts by postcomposition on the whole tower. -/
private def action (r : ℕ) [Fact r.Prime] : Endo W →+* Module.End ℤ_[r] (Tower W r) where
  toFun f := TateModule.mapLinearMap f.pointMapHom
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply TateModule.ext
    intro k
    apply Subtype.ext
    exact Isogeny.Hom.zero_pointMap (W₂ := W.toAffine) (TateModule.proj k x).val
  map_one' := by
    apply LinearMap.ext
    intro x
    apply TateModule.ext
    intro k
    apply Subtype.ext
    exact Isogeny.Hom.id_pointMap (TateModule.proj k x).val
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply TateModule.ext
    intro k
    apply Subtype.ext
    exact Isogeny.Hom.add_pointMap f g (TateModule.proj k x)
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    apply TateModule.ext
    intro k
    apply Subtype.ext
    exact Isogeny.Hom.comp_pointMap f g (TateModule.proj k x)

/-- Compare determinants on every prime-power torsion group. -/
private theorem degree_matrix (hr : (r : F) ≠ 0)
    (b : Module.Basis (Fin 2) ℤ_[r] (Tower W r)) (f : Endo W) :
    (LinearMap.toMatrix b b (action W r f)).det = (f.degree : ℤ_[r]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · have : Subsingleton (ZMod (r ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨a,ha⟩ := project_basis W hr b k hk
  have he := compatible_matrix (PadicInt.toZModPow k) (TateModule.proj k)
    (fun t x => TateModule.proj_smul t x k) b a ha (action W r f) (f.torsionLinearMap (r ^ k))
    (fun x => Subtype.ext (by rfl))
  rw [RingHom.map_det, he, LinearMap.det_toMatrix, map_natCast]
  exact Isogeny.Hom.det_torsionLinearMap (by simpa using pow_ne_zero k hr) f

private theorem frame_matrix {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (e : (Fin 2 → R) ≃ₗ[R] A) (g : Module.End R A) (x : Fin 2 → R) :
    e (LinearMap.toMatrix ((Pi.basisFun R (Fin 2)).map e) ((Pi.basisFun R (Fin 2)).map e) g *ᵥ x)
        = g (e x) := by
  let a := (Pi.basisFun R (Fin 2)).map e
  have ha (z : A) : ⇑(a.repr z) = e.symm z :=
    funext fun i => Pi.basisFun_repr R (Fin 2) (e.symm z) i
  have hm := LinearMap.toMatrix_mulVec_repr a a g (e x)
  rw [ha, e.symm_apply_apply, ha] at hm
  change e (LinearMap.toMatrix a a g *ᵥ x) = _
  rw [hm, e.apply_symm_apply]

/-- The integral representation of the actual endomorphism ring can be
chosen with any prescribed frame at the first level. -/
theorem matrices (hr : (r : F) ≠ 0) (e : Frame W r) : Nonempty (Matrices W e) := by
  obtain ⟨b,hb⟩ := lift_frame W hr e
  refine ⟨⟨(LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp (action W r),
    degree_matrix W hr b, ?_⟩⟩
  intro f x
  let a := (Pi.basisFun (ZMod r) (Fin 2)).map e
  have he := compatible_matrix PadicInt.toZMod (first W r)
    (first_smul W) b a hb (action W r f) (f.torsionLinearMap r) (fun x => Subtype.ext (by rfl))
  change e (PadicInt.toZMod.mapMatrix (LinearMap.toMatrix b b (action W r f)) *ᵥ x) = _
  rw [he]
  exact frame_matrix e _ x

#print axioms matrices

end PrimeTwists.Elliptic
