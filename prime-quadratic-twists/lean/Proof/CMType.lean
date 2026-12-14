import CMClassification
import CMResidue
import FullEmbedding

/-!
# Reading the chosen CM type from an orbit

The differential on the full ring of integers is required to be the
reduction of a specified characteristic-zero embedding. Equality at
the chosen discriminant root already imposes this whole condition.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField
open CMWindow
variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p} {n : ℕ}
    {P : SpecialFibre n s} {F : Domain} {D : ℤ} {m : ℕ} {H : Fundamental D m}
    {ι : F.K →ₐ[ℚ] Tate.K}

structure Setting (P : SpecialFibre n s) (H : Fundamental D m)
    (F : Domain) (ι : F.K →ₐ[ℚ] Tate.K) : Prop where
  h3 : 3 < p
  hn : n ≠ 0
  hd : D.natAbs.Coprime (2*n*p)
  hc : F.c = c D m

namespace Setting
variable (W : Setting P H F ι)

abbrev M := P.model W.h3 W.hn W.hd
abbrev Source := AtRoot H W.M (root s F ι)

theorem tangent (i : P.I) (x : W.M.Vectors m i) :
    (H.read (W.M.localAction i) x).1 = root s F ι ↔
    (P.tangent i).comp (fullEmbedding H F W.hc (W.M.A i) x) = residue s F ι := by
  let g := (P.tangent i).comp (fullEmbedding H F W.hc (W.M.A i) x)
  have hg : (H.read (W.M.localAction i) x).1 = g (2*F.theta-1) := by
    change P.tangent i ((W.M.A i).ι x.val) = _
    rw [H.omega]
    refine congrArg (P.tangent i) (show _ = fullEmbedding H F W.hc (W.M.A i) x
      (2*F.theta-1) from ?_)
    rw [map_sub, map_mul, map_ofNat, map_one, Domain.theta, fullEmbedding_omega]
  rw [hg, root]
  change g _ = _ ↔ g = _
  constructor
  · intro h
    apply theta_ext F
    rw [map_sub, map_mul, map_ofNat, map_one, map_sub, map_mul, map_ofNat, map_one] at h
    have hh := congrArg (fun z : s.field => z + 1) h
    simp only [sub_add_cancel] at hh
    exact mul_left_cancel₀ s.two_ne hh
  · intro h
    rw [h]

def typed (o : W.Source) : Typed P F (residue s F ι) o.val.1 :=
  ⟨fullEmbedding H F W.hc (W.M.A o.val.1) o.val.2.out,
    (W.tangent _ _).mp o.property⟩

theorem typed_omega (o : W.Source) :
    (W.typed o).val F.theta = H.embedding (W.M.A o.val.1) o.val.2.out
      QuadraticAlgebra.omega :=
  fullEmbedding_omega H F W.hc _ _

theorem level_read (L : Labelling P F (residue s F ι)) (o : W.Source) :
    level (packet L o.val.1 (W.typed o)) = (W.M.read H o.val).2 := by
  funext j
  change (((P.subgroup o.val.1 ((W.typed o).val F.theta)).val :
      ZMod (Level.modulus n j))) = levelCRT W.hn (P.subgroup o.val.1
        (H.embedding (W.M.A o.val.1) o.val.2.out QuadraticAlgebra.omega)) j
  rw [W.typed_omega, levelCRT_apply]

#print axioms tangent
#print axioms level_read
end Setting
end PrimeTwists.Canonical
