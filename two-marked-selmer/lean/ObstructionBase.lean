import ObstructionSection
import LocalLiftClass
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective

/-!
# Working over the algebraic closure with the marked Weierstrass equation

The table of coefficients after base change can also come from an integral
model. Recording the entrywise identities avoids identifying two different
proofs about a point by a change of Weierstrass coordinates.
-/

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical
open TwoMarked.Orbit (weier B0)
namespace TwoMarked.Obstruction
variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F
local notation "ι" => (algebraMap F K)

structure Extension (a b r s : F) (a' b' r' s' : AlgebraicClosure F) where
  fa : ι a = a'
  fb : ι b = b'
  fr : ι r = r'
  fs : ι s = s'
  send : (weier a b r s).toAffine.Point →+ (weier a' b' r' s').toAffine.Point
  send_some : ∀ x y (h : (weier a b r s).toAffine.Nonsingular x y), ∃ h',
    send (Point.some x y h) = Point.some (ι x) (ι y) h'
  act : (K ≃ₐ[F] K) → (weier a' b' r' s').toAffine.Point →+ (weier a' b' r' s').toAffine.Point
  act_some : ∀ σ x y (h : (weier a' b' r' s').toAffine.Nonsingular x y), ∃ h',
    act σ (Point.some x y h) = Point.some (σ x) (σ y) h'

namespace Extension
variable {a b r s : F} {a' b' r' s' : AlgebraicClosure F} (e : Extension a b r s a' b' r' s')

include e in
theorem weier_eq : (weier a b r s)⁄K = weier a' b' r' s' := by
  ext <;> simp [weier,WeierstrassCurve.baseChange,e.fa,e.fb,e.fr,e.fs]

def ptCast {L : Type} [Field L] {W V : WeierstrassCurve L} (h : W=V) :
    W.toAffine.Point ≃+ V.toAffine.Point :=
  AddEquiv.cast (M := fun C : WeierstrassCurve L => C.toAffine.Point) h

theorem ptCast_some {L : Type} [Field L] {W V : WeierstrassCurve L} (h : W=V) {x y : L}
    (H : W.toAffine.Nonsingular x y) :
    ∃ H', ptCast h (.some x y H) = .some x y H' := by
  subst V
  exact ⟨H,rfl⟩

theorem ptCast_inv {L : Type} [Field L] {W V : WeierstrassCurve L} (h : W=V) {x y : L}
    (H : V.toAffine.Nonsingular x y) :
    ∃ H', (ptCast h).symm (.some x y H) = .some x y H' := by
  subst V
  exact ⟨H,rfl⟩

def canonical (a b r s : F) : Extension a b r s (ι a) (ι b) (ι r) (ι s) := by
  have h : (weier a b r s)⁄F = weier a b r s := by
    ext <;> simp
  have h' : (weier a b r s)⁄K = weier (ι a) (ι b) (ι r) (ι s) := by
    ext <;> simp [WeierstrassCurve.baseChange,weier]
  exact {
    fa := rfl
    fb := rfl
    fr := rfl
    fs := rfl
    send := (ptCast h').toAddMonoidHom.comp
      ((Point.map (W' := (weier a b r s).toAffine) (Algebra.ofId F K)).comp
        (ptCast h).symm.toAddMonoidHom)
    send_some := by
      intro x y hx
      obtain ⟨hx',he⟩ := ptCast_inv h hx
      simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,he,Point.map_some]
      exact ptCast_some h' _
    act := fun σ => (ptCast h').toAddMonoidHom.comp
      ((Point.map (W' := (weier a b r s).toAffine) σ.toAlgHom).comp
        (ptCast h').symm.toAddMonoidHom)
    act_some := by
      intro σ x y hx
      obtain ⟨hx',he⟩ := ptCast_inv h' hx
      simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,he,Point.map_some]
      exact ptCast_some h' _
  }

theorem send_injective : Function.Injective e.send := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x,y,h⟩)
  · exact fun _ => rfl
  · obtain ⟨h',he⟩ := e.send_some x y h
    rw [he,Point.zero_def]
    intro hc
    cases hc

theorem act_send (σ : K ≃ₐ[F] K) (P : (weier a b r s).toAffine.Point) :
    e.act σ (e.send P) = e.send P := by
  rcases P with _ | ⟨x,y,h⟩
  · change e.act σ (e.send 0) = e.send 0
    rw [map_zero,map_zero]
  · obtain ⟨h',he⟩ := e.send_some x y h
    obtain ⟨_,he'⟩ := e.act_some σ _ _ h'
    rw [he,he']
    simp only [σ.commutes]

include e in
theorem send_nonsingular {x y : F}
    (h : (weier a' b' r' s').toAffine.Nonsingular (ι x) (ι y)) :
    (weier a b r s).toAffine.Nonsingular x y := by
  rw [← e.weier_eq] at h
  have hs := ((weier a b r s).toAffine.baseChange_nonsingular
    (f := Algebra.ofId F K) (ι).injective x y).mp h
  have hw : (weier a b r s)⁄F = weier a b r s := by
    ext <;> simp
  rw [← hw]
  exact hs

theorem exists_half [CharZero F] (hd : (weier a' b' r' s').Δ ≠ 0)
    (P : (weier a' b' r' s').toAffine.Point) : ∃ U, U + U = P := by
  let : (weier a' b' r' s').toAffine.IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hd⟩
  obtain ⟨U,hU⟩ := nsmul_surjective (weier a' b' r' s').toAffine (n := 2) (by norm_num) P
  exact ⟨U,by simpa only [two_nsmul] using hU⟩

/-- The three marked abscissæ and their negatives on the elliptic curve
are rational over the ground field. Neither can occur as a geometric half
of a class which is nonzero modulo doubling. -/
theorem good_half {P : (weier a b r s).toAffine.Point}
    (hn : ¬ LocalLift.IsDouble P)
    {U : (weier a' b' r' s').toAffine.Point} (hu : U+U = e.send P) :
    ∃ u A, ∃ h : (weier a' b' r' s').toAffine.Nonsingular u A,
      U = Point.some u A h ∧ A ≠ 0 ∧ A+a'*u+b' ≠ 0 := by
  have hn' (R : (weier a b r s).toAffine.Point) : e.send R ≠ U := by
    intro he
    apply hn
    exact ⟨R,e.send_injective (by rw [map_add,he,hu])⟩
  rcases U with _ | ⟨u,A,h⟩
  · exact (hn' 0 e.send.map_zero).elim
  refine ⟨u,A,h,rfl,?_⟩
  by_contra! hbad
  have hf : A = 0 ∨ A+a'*u+b' = 0 := or_iff_not_imp_left.mpr hbad
  have hp : (u-r')*(u-s')*(u-(-r'-s')) = 0 := by
    rw [← show Orbit.curve a' b' r' s' u A from
      (Orbit.equation_iff_curve ..).mp h.1]
    rcases hf with hA | hB
    · simp [hA]
    · linear_combination A*hB
  obtain ⟨x,hx⟩ : ∃ x : F, ι x = u := by
    rcases mul_eq_zero.mp hp with h₀ | h₀
    · rcases mul_eq_zero.mp h₀ with h₁ | h₁
      · exact ⟨r,e.fr.trans (sub_eq_zero.mp h₁).symm⟩
      · exact ⟨s,e.fs.trans (sub_eq_zero.mp h₁).symm⟩
    · exact ⟨-r-s,by rw [map_sub,map_neg,e.fr,e.fs];exact (sub_eq_zero.mp h₀).symm⟩
  obtain ⟨y,hy⟩ : ∃ y : F, ι y = A := by
    rcases hf with hA | hB
    · exact ⟨0,(map_zero _).trans hA.symm⟩
    · refine ⟨-a*x-b,?_⟩
      rw [map_sub,map_mul,map_neg,e.fa,e.fb,hx]
      linear_combination -hB
  subst u A
  obtain ⟨_,he⟩ := e.send_some x y (e.send_nonsingular h)
  exact hn' _ he

include e in
theorem delta (hd : (weier a b r s).Δ ≠ 0) : (weier a' b' r' s').Δ ≠ 0 := by
  rw [← e.weier_eq]
  change ((weier a b r s).map ι).Δ ≠ 0
  rw [map_Δ]
  exact (map_ne_zero _).mpr hd

include e in
theorem separate (hr : r+2*s ≠ 0) : r'+2*s' ≠ 0 := by
  simpa only [map_add,map_ofNat,map_mul,e.fr,e.fs] using (map_ne_zero ι).mpr hr

include e in
theorem map_B0 : (ι).mapMatrix (B0 a b r s) = B0 a' b' r' s' := by
  rw [Orbit.map_B0,e.fa,e.fb,e.fr,e.fs]

include e in
theorem fixed (σ : K ≃ₐ[F] K) : σ a'=a' ∧ σ b'=b' ∧ σ r'=r' ∧ σ s'=s' := by
  rw [← e.fa,← e.fb,← e.fr,← e.fs]
  exact ⟨σ.commutes _,σ.commutes _,σ.commutes _,σ.commutes _⟩

theorem twice {P : (weier a b r s).toAffine.Point}
    {U : (weier a' b' r' s').toAffine.Point}
    (hu : U+U = e.send P) (σ : K ≃ₐ[F] K) :
    (e.act σ U - U) + (e.act σ U - U) = 0 := by
  rw [sub_add_sub_comm,← map_add,hu,act_send,sub_self]

end Extension
end TwoMarked.Obstruction

#print axioms TwoMarked.Obstruction.Extension.good_half
#print axioms TwoMarked.Obstruction.Extension.exists_half
