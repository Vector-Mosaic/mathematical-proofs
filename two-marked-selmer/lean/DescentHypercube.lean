import DescentGlobal
import OrbitAddition
import OrbitChange

/-! Exact comparison of the two-torsion from Selmer.lean and the
explicit stabilizer acting on the four-slot tensor. -/

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve
namespace TwoMarked.Selmer.Descent

abbrev equation (x : Label) (F : Type) [Field F] :=
  Orbit.weier (x.1 : F) x.2.1 x.2.2.1 x.2.2.2

theorem shortEq (x : Label) (F : Type) [Field F] : (model x)⁄F = equation x F := by
  ext <;> simp [equation,Orbit.weier,model,third,WeierstrassCurve.baseChange]

def coords (x : Label) (F : Type) [Field F] [DecidableEq F] :
    Points x F ≃+ (equation x F).toAffine.Point :=
  pointCast (shortEq x F)

theorem coords_some {x : Label} {F : Type} [Field F] [DecidableEq F] {a b : F}
    (h : ((model x)⁄F).toAffine.Nonsingular a b) :
    ∃ h', coords x F (.some a b h) = .some a b h' :=
  pointCast_some (shortEq x F) h

theorem coords_inv {x : Label} {F : Type} [Field F] [DecidableEq F] {a b : F}
    (h : (equation x F).toAffine.Nonsingular a b) :
    ∃ h', (coords x F).symm (.some a b h) = .some a b h' := by
  have hs : ((model x)⁄F).toAffine.Nonsingular a b := by rw [shortEq]; exact h
  exact ⟨hs,((coords x F).symm_apply_eq).mpr (coords_some hs).choose_spec.symm⟩

section
variable {x : Label} {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]

/-- Base change in the equation used in the geometric calculation. -/
def move (x : Label) (f : F →+* L) :
    (equation x F).toAffine.Point →+ (equation x L).toAffine.Point :=
  (coords x L).toAddMonoidHom.comp
    ((Point.map (W' := (model x).toAffine) f.toIntAlgHom).comp
      (coords x F).symm.toAddMonoidHom)

theorem move_some (f : F →+* L) (a b : F)
    (h : (equation x F).toAffine.Nonsingular a b) :
    ∃ h', move x f (.some a b h) = .some (f a) (f b) h' := by
  obtain ⟨h',he⟩ := coords_inv h
  simp only [move,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,he,Point.map_some]
  exact coords_some _

theorem delta (F : Type) [Field F] [CharZero F] (hd : (model x).Δ ≠ 0) :
    (equation x F).Δ ≠ 0 := by
  rw [← shortEq]
  change ((model x).map (algebraMap ℤ F)).Δ ≠ 0
  rw [map_Δ]
  exact Int.cast_ne_zero.mpr hd

theorem separate (F : Type) [Field F] [CharZero F] (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0) :
    (x.2.2.1 : F) + 2*x.2.2.2 ≠ 0 := by exact_mod_cast hr

theorem move_coords (f : F →+* L) (P : Points x F) :
    move x f (coords x F P) =
      coords x L (Point.map (W' := (model x).toAffine) f.toIntAlgHom P) := by
  simp only [move,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]

theorem coords_geo (P : Points x F) :
    move x (algebraMap F (AlgebraicClosure F)) (coords x F P) =
      coords x (AlgebraicClosure F) (geo F x P) := by
  rw [move_coords]
  cases P <;> rfl

omit [DecidableEq F] in
theorem coords_localAct [CharZero F] (τ : LocalGroup F) (P : Points x (AlgebraicClosure F)) :
    move x τ.toRingEquiv.toRingHom (coords x (AlgebraicClosure F) P) =
      coords x (AlgebraicClosure F) (localAct F x τ P) := by
  rw [move_coords]
  cases P <;> rfl

theorem coords_push (F : Type) [Field F] [CharZero F] (P : Points x K) :
    move x (embedding F).toRingHom (coords x K P) =
      coords x (AlgebraicClosure F) (push F x P) := by
  rw [move_coords]
  cases P <;> rfl

theorem coords_act (σ : G) (P : Points x K) :
    move x σ.toAlgHom.toRingHom (coords x K P) = coords x K (act x σ P) := by
  rw [move_coords]
  cases P <;> rfl

end
variable {x : Label} {F L : Type} [Field F] [Field L]

theorem move_inclusion [CharZero L] [IsAlgClosed L] (hd : (model x).Δ ≠ 0)
    (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0) (f : F →+* L)
    (T : (equation x F).toAffine.Point) (ht : T + T = 0)
    {U : (equation x L).toAffine.Point} (hu : U + U = 0) (he : move x f T = U) :
    Orbit.G.map f (Orbit.inclusion T ht) = Orbit.inclusion U hu := by
  subst U
  apply Orbit.inclusion_map f (delta L hd) (separate L hr) _ (move x f) (move_some f)
  rw [Orbit.map_B0]
  simp only [map_intCast]

theorem coords_two (T : torsion x) : coords x K T.val + coords x K T.val = 0 := by
  rw [← map_add,show T.val + T.val = 0 from T.property,map_zero]

def slotMap (x : Label) (T : torsion x) : Orbit.G K :=
  Orbit.inclusion (coords x K T.val) (coords_two T)

theorem slotMap_inj (x : Label) : Function.Injective (slotMap x) := by
  intro T U he
  exact Subtype.ext ((coords x K).injective
    (Orbit.inclusion_injective _ _ (coords_two T) (coords_two U) he))

theorem slotMap_add (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (T U : torsion x) : slotMap x (T+U) = slotMap x T * slotMap x U := by
  have he {A B : (equation x K).toAffine.Point} (ha : A+A=0) (hb : B+B=0) (e : A=B) :
      Orbit.inclusion A ha = Orbit.inclusion B hb := by subst B; rfl
  have htu : coords x K T.val + coords x K U.val +
      (coords x K T.val + coords x K U.val) = 0 := by
    rw [add_add_add_comm,coords_two,coords_two,zero_add]
  exact (he (coords_two (T+U)) htu (map_add (coords x K) T.val U.val)).trans
    (Orbit.inclusion_add (delta K hd) (separate K hr) _ _ (coords_two T) (coords_two U) htu)

theorem slotMap_equivariant (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (σ : G) (T : torsion x) : Orbit.γ ℚ σ (slotMap x T) = slotMap x (torsionAction x σ T) :=
  move_inclusion hd hr _ _ (coords_two T) (coords_two (torsionAction x σ T)) (coords_act σ T.val)

theorem slotMap_image (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (u : Orbit.G K) : u • base x = base x ↔ ∃ T, slotMap x T = u := by
  rw [base,Orbit.inclusion_stabilizer (delta K hd) (separate K hr)]
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨Q,rfl⟩ := (coords x K).surjective T
    have hq : Q+Q=0 := by
      apply (coords x K).injective
      rw [map_add,hT,map_zero]
    exact ⟨⟨Q,hq⟩,rfl⟩
  · rintro ⟨T,rfl⟩
    exact ⟨_,coords_two T,rfl⟩

def stabilizer (x : Label) (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0) :
    Stabilizer x where
  i := slotMap x
  add := slotMap_add hd hr
  inj := slotMap_inj x
  equivariant := slotMap_equivariant hd hr
  image := slotMap_image hd hr

theorem push_two (F : Type) [Field F] [CharZero F] (T : torsion x) :
    coords x (AlgebraicClosure F) (push F x T.val) +
      coords x (AlgebraicClosure F) (push F x T.val) = 0 := by
  rw [← map_add,← map_add,show T.val + T.val = 0 from T.property,map_zero,map_zero]

theorem stabilizer_push (F : Type) [Field F] [CharZero F] (hd : (model x).Δ ≠ 0)
    (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0) (T : torsion x) :
    Orbit.G.map (embedding F).toRingHom ((stabilizer x hd hr).i T) =
      Orbit.inclusion (coords x (AlgebraicClosure F) (push F x T.val)) (push_two F T) :=
  move_inclusion hd hr _ _ (coords_two T) (push_two F T) (coords_push F T.val)

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.stabilizer
#print axioms TwoMarked.Selmer.Descent.stabilizer_push
