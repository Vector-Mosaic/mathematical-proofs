import SeedTransfer
import ProjectEigen
import ProjectResidue
import RankWitness
import Mirror

/-!
# Prime twists with an infinite-order rational point

Run the detection argument on the component that descends to the
varying twist. No hypothesis is imposed on the rank of the fixed twist.
When the original point is nontorsion but its component is unknown,
both possible orderings of the discriminants are considered.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve OrderTate
open OrientationCube CMWindow ComplexAdic
set_option maxHeartbeats 1500000

variable {B : ShortCurve} {δ d : ℤ} {n M m₀ : ℕ} {ε : ℤˣ}

/-- At most one of the two orderings can lose a nontorsion seed. -/
theorem either_part (Y : ClassPoint B δ d) (h : δ * d < 0) (hY : addOrderOf Y.point = 0) :
    addOrderOf (part Y) = 0 ∨ addOrderOf (part (mirror Y)) = 0 := by
  have hc := Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
  rw [MonoidHom.mul_apply] at hc
  have ho := Kummer.nontorsion_combination hY (Tate.act B.model cc Y.point)
  rcases Int.units_eq_one_or (Y.qD.χ cc) with hs | hs
  · have ht : Y.qd.χ cc = -1 := by simpa [hs] using hc
    simpa [part, mirror_qD, mirror_point, hs, ht] using ho.symm
  · have ht : Y.qd.χ cc = 1 := by simpa [hs] using hc
    simpa [part, mirror_qD, mirror_point, hs, ht] using ho

/-- Reduction models and unordered lifts for this one seed. Any class
presentation with the required specializations is allowed. -/
def Lifts (n : ℕ) (Y : ClassPoint B δ d) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
    p.Coprime b → p.Coprime n → 3 < p →
    ∃ T : ReductionModel n δ s, HasLifting (fun _ _ _ _ => True) Y T

theorem window_inert {p : ℕ} [hp : Fact p.Prime] (s : Fibre B p)
    {H : Type} [CommGroup H] {D : Prescription GQ H} (W : CMWindow n δ ε p D)
    (m : Shell D) (Y : ClassPoint B δ ((ε : ℤ) * m.val)) :
    (Y.qD.χ * Y.qd.χ) (frob p) = -1 := by
  have hs := (W.pair m).imag
  have hh : (δ * ((ε : ℤ) * m.val)).natAbs = δ.natAbs * m.val := by
    rw [Int.natAbs_mul, SeedWindow.abs_mul]
  have he : δ * ((ε : ℤ) * m.val) = -(δ.natAbs:ℤ) * m.val := by
    rw [neg_mul, ← Int.natCast_mul, ← hh, Int.natCast_natAbs,
      abs_of_neg (show δ * ((ε : ℤ) * m.val) < 0 by omega), neg_neg]
  have hr : legendreSym p (δ * ((ε : ℤ) * m.val)) = -1 := he.symm ▸ W.inert m.val m.property.1
  have hdiv : ¬(p:ℤ) ∣ δ * ((ε : ℤ) * m.val) := by
    intro hd
    have hz := (legendreSym.eq_zero_iff p _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
    omega
  exact Units.ext ((Y.qD.mul_at_frob Y.qd hp.out s.odd hdiv).trans hr)

/-- Preserving the local classes, obtain a rational point of infinite
order on the specified varying twist at every prime in a single class. -/
theorem positive_local (hnf : NewformInput embedding)
    (hn : n ≠ 0) (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : n.primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (h : HeegnerPair n δ ((ε : ℤ) * m₀))
    (Y : ClassPoint B δ ((ε : ℤ) * m₀))
    (hY : addOrderOf (part Y) = 0) (lift : Lifts n Y) :
    ChebotarevClass fun r => r.Coprime M ∧ localClass M.primeFactors m₀ r ∧
      ∃ hd : (((ε : ℤ) * (r : ℤ) : ℤ) : ℚ) ≠ 0,
        0 < (B.twist ((ε : ℤ) * (r : ℤ) : ℤ) hd).rank := by
  obtain ⟨q,hq,⟨t⟩⟩ := Fibre.some_fibre B
  obtain ⟨p,hp,s,H,hH,D,W,n₀,Z,β₀,hfrob,hloc,_,hseed,hl⟩ :=
    SeedWindow.find_window (C := fun _ _ _ _ => True)
      hn hM h8 hN hc h Y trivial (part Y)
      (fun g _ => part_eigen Y (h.imag.trans (by decide : (-4 : ℤ) < 0)) g) hY lift t
  have h2 := dvd_trans (by decide : 2 ∣ 8) W.eight
  have hneg (m : Shell D) := (W.pair m).imag.trans (by decide : (-4 : ℤ) < 0)
  have primes := propagate_part t Z h.modD hnf hfrob h2 n₀ β₀ (Y.qD.χ (frob p) : ℤ)
    (by
      intro m β
      rw [part_at (Z.Y m β) (hneg m) (frob p) (window_inert s W m _),
        (Z.Y m β).qD.χ_unique Y.qD])
    (fun m β g => Tate.genus_fixed_sq B (Z.Y m β).qD (Z.Y m β).qd _
      (fun σ _ => part_eigen (Z.Y m β) (hneg m) σ) g)
    (by
      unfold part at hl ⊢
      rwa [hseed, (Z.Y n₀ β₀).qD.χ_unique Y.qD])
  apply primes.mono
  rintro r _ ⟨hr,β,hβ⟩
  let m : Shell D := ⟨r,hr⟩
  have hd : (((ε : ℤ) * (r : ℤ) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Z.Y m β).qd.nonzero
  exact ⟨(hloc m).1, (hloc m).2, hd,
    rank_of_part (Z.Y m β) hd (part_eigen _ (hneg m)) hβ⟩

/-- One fixed sign and one positive-density prime class of positive rank. -/
def PositiveClass (B : ShortCurve) : Prop :=
  ChebotarevClass (fun r => ∃ hr : r.Prime, 0 < (B.primeTwist r hr).rank) ∨
  ChebotarevClass (fun r => ∃ hr : r.Prime, 0 < (B.negPrimeTwist r hr).rank)

theorem pair_avoids (hn : n ≠ 0) (h : HeegnerPair n δ d) : d.natAbs.Coprime (8*n) := by
  have ho : d.natAbs.Coprime 2 := by
    rw [Nat.coprime_two_right, Int.natAbs_odd, Int.odd_iff]
    have h4 := h.modd.eq
    omega
  refine Nat.coprime_mul_iff_right.mpr ⟨ho.pow_right 3, Seed.Avoids.coprime ?_ hn⟩
  intro p hp hprime hpd
  let _ : Fact p.Prime := ⟨hprime⟩
  have hz : legendreSym p (δ * d) = 0 :=
    (legendreSym.eq_zero_iff p _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpd) δ))
  rw [h.split.2 p hp hprime, legendreSym.at_one] at hz
  omega

theorem signed_index (h : d ≠ 0) :
    ∃ (ε : ℤˣ) (m : ℕ), d = (ε : ℤ) * m := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-1,d.natAbs,by simp [abs_of_neg h]⟩
  · exact ⟨1,d.natAbs,by simp [abs_of_pos h]⟩

/-- In the chosen ordering the projection eliminates any contribution
from the fixed twist, independently of its Mordell–Weil rank. -/
theorem positive_class (hnf : NewformInput embedding)
    (hn : n ≠ 0) (h : HeegnerPair n δ d) (Y : ClassPoint B δ d)
    (hY : addOrderOf (part Y) = 0) (lift : Lifts n Y) :
    PositiveClass B := by
  obtain ⟨ε,m,rfl⟩ := signed_index Y.qd.nonzero
  have hpos : 0 < 8*n := by positivity
  have hc := pair_avoids hn h
  rw [SeedWindow.abs_mul] at hc
  have hcl := positive_local hnf hn hpos (dvd_mul_right _ _)
    (Nat.primeFactors_mono (dvd_mul_left _ _) hpos.ne') hc h Y hY lift
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left
    apply hcl.mono
    rintro r hr ⟨_,_,hd,hpos⟩
    refine ⟨hr,?_⟩
    simpa [ShortCurve.primeTwist] using hpos
  · right
    apply hcl.mono
    rintro r hr ⟨_,_,hd,hpos⟩
    refine ⟨hr,?_⟩
    simpa [ShortCurve.negPrimeTwist] using hpos

theorem reverse_pair (h : HeegnerPair n δ d) (hb : 2 < d.natAbs) :
    HeegnerPair n d δ :=
  ⟨hb, (by decide : 1 < 2).trans h.big, h.varying, h.fixed, h.modd, h.modD, h.cop.symm,
    by rw [mul_comm]; exact h.imag, by rw [mul_comm]; exact h.split⟩

/-- For the signed conclusion no choice of component at the seed is
needed. One of the orderings works. The lifting assumption for the
other ordering need not be used. -/
theorem positive_from_pair (hnf : NewformInput embedding)
    (hn : n ≠ 0) (h : HeegnerPair n δ d) (hb : 2 < d.natAbs)
    (Y : ClassPoint B δ d) (hY : addOrderOf Y.point = 0)
    (left : Lifts n Y) (right : Lifts n (mirror Y)) :
    PositiveClass B := by
  rcases either_part Y (h.imag.trans (by decide : (-4:ℤ) < 0)) hY with hy | hy
  · exact positive_class hnf hn h Y hy left
  · exact positive_class hnf hn (reverse_pair h hb) _ hy right

/-- The positive-rank half of the signed conjecture. -/
theorem proportion (h : PositiveClass B) :
    PrimeProportion (fun p => ∃ hp : p.Prime,
      0 < (B.primeTwist p hp).rank ∨ 0 < (B.negPrimeTwist p hp).rank) := by
  rcases h with h | h
  · exact h.proportion.mono fun _ _ ⟨hp,ha⟩ => ⟨hp,.inl ha⟩
  · exact h.proportion.mono fun _ _ ⟨hp,ha⟩ => ⟨hp,.inr ha⟩

#print axioms positive_from_pair
#print axioms proportion
#print axioms positive_local
#print axioms either_part
end PrimeTwists.Varying
