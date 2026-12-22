import GlueTranslate
import QuarticGapChoices

/-!
# Multiplicity of integral tensor orbits

The local bounded-coset theorem shows that only primes dividing the quartic
discriminant need be considered. The support below retains exactly those
with more than one choice. This gives an indexed equivalence with the
finite product used in the sieve, not only an equality of cardinalities.
-/

noncomputable section
open TwoMarked.Orbit TwoMarked.QuarticGap
namespace TwoMarked.Glue

def mult (B : Mat ℚ) (n : ℕ) : ℕ :=
  if hp : n.Prime then Nat.card (At B ⟨n,hp⟩) else 1

theorem mult_prime (B : Mat ℚ) (p : Nat.Primes) :
    mult B p.val = Nat.card (At B p) := by
  rw [mult,dite_eq_left p.property]

theorem mult_smul (B : Mat ℚ) (u : G ℚ) (n : ℕ) : mult (u • B) n = mult B n := by
  unfold mult
  split
  · exact (Nat.card_congr (at_translate B u _)).symm
  · rfl

def D (A : Mat ℤ) := disc (quarticOf A 0)

theorem disc_atPlace (A : Mat ℤ) (p : Nat.Primes) :
    disc (quarticOf (atPlace (rationalize A) p) 0) = (D A : Local p) := by
  unfold atPlace rationalize D
  rw [← map_quarticOf, ← map_disc, ← map_quarticOf, ← map_disc]
  exact Rat.cast_intCast _

theorem At_finite {A : Mat ℤ} (hn : D A ≠ 0) (p : Nat.Primes) :
    Finite (At (rationalize A) p) := by
  apply Set.Finite.to_subtype
  apply finite_choices (integral_atPlace A p)
  rw [disc_atPlace]
  exact_mod_cast hn

theorem At_nonempty (A : Mat ℤ) (p : Nat.Primes) :
    Nonempty (At (rationalize A) p) :=
  ⟨⟨localClass 1, choices_one.mpr (integral_atPlace A p)⟩⟩

theorem mult_pos {A : Mat ℤ} (hn : D A ≠ 0) (n : ℕ) : 0 < mult (rationalize A) n := by
  unfold mult
  split
  · rename_i hp
    let : Finite (At (rationalize A) ⟨n,hp⟩) := At_finite hn _
    let : Nonempty (At (rationalize A) ⟨n,hp⟩) := At_nonempty _ _
    exact Nat.card_pos
  · exact Nat.one_pos

theorem local_card_one {p : ℕ} [Fact p.Prime] {B : Mat ℚ_[p]}
    (hint : LocalLift.integral B) (hu : ‖disc (quarticOf B 0)‖ = 1) :
    Nat.card ↥(choices B) = 1 := by
  have he := choices_unit hint hu
  have hu' := (Set.eq_singleton_iff_unique_mem.mp he).2
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext ((hu' _ a.property).trans (hu' _ b.property).symm)⟩,
      ⟨⟨localClass 1,choices_one.mpr hint⟩⟩⟩

theorem mult_unit (A : Mat ℤ) (p : Nat.Primes) (hp : ¬p.val ∣ (D A).natAbs) :
    mult (rationalize A) p.val = 1 := by
  rw [mult_prime]
  apply local_card_one (integral_atPlace A p)
  rw [disc_atPlace,norm_int_iff]
  exact p.property.coprime_iff_not_dvd.mpr hp

def support (A : Mat ℤ) : Finset ℕ :=
  (D A).natAbs.primeFactors.filter (fun p => 1 < mult (rationalize A) p)

theorem supported {A : Mat ℤ} {n : ℕ} (hn : n ∈ support A) :
    n.Prime ∧ 1 < mult (rationalize A) n := by
  obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hn
  exact ⟨(Nat.mem_primeFactors.mp hf).1,hm⟩

theorem mem_support {A : Mat ℤ} (hn : D A ≠ 0) (n : ℕ) :
    n ∈ support A ↔ 1 < mult (rationalize A) n := by
  refine ⟨fun h => (supported h).2,fun h => ?_⟩
  have hp : n.Prime := by
    by_contra h'
    rw [mult, dite_eq_right h'] at h
    exact (lt_irrefl _) h
  have hd : n ∣ (D A).natAbs := by
    by_contra h'
    exact (ne_of_gt h) (mult_unit A ⟨n,hp⟩ h')
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,Int.natAbs_ne_zero.mpr hn⟩,h⟩

def pSupport (A : Mat ℤ) : Finset Nat.Primes :=
  (support A).attach.map ⟨fun n : ↥(support A) => ⟨n.val,(supported n.property).1⟩,
    fun a b h => Subtype.ext (show a.val = b.val from congrArg (fun p : Nat.Primes => p.val) h)⟩

theorem mem_pSupport {A : Mat ℤ} (p : Nat.Primes) :
    p ∈ pSupport A ↔ p.val ∈ support A := by
  rw [pSupport,Finset.mem_map]
  constructor
  · rintro ⟨n,_,rfl⟩
    exact n.property
  · intro hp
    exact ⟨⟨p.val,hp⟩,Finset.mem_attach _ _,rfl⟩

def pSupport_equiv (A : Mat ℤ) : ↥(pSupport A) ≃ ↥(support A) where
  toFun p := ⟨p.val.val,(mem_pSupport _).mp p.property⟩
  invFun n := ⟨⟨n.val,(supported n.property).1⟩,(mem_pSupport _).mpr n.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem outside {A : Mat ℤ} (hn : D A ≠ 0) (p : Nat.Primes) (hp : p ∉ pSupport A) :
    Nonempty (At (rationalize A) p) ∧ Subsingleton (At (rationalize A) p) := by
  have h : mult (rationalize A) p.val ≤ 1 :=
    not_lt.mp fun h => hp ((mem_pSupport _).mpr ((mem_support hn p.val).mpr h))
  rw [mult_prime] at h
  let : Finite (At (rationalize A) p) := At_finite hn p
  exact ⟨At_nonempty _ _,Finite.card_le_one_iff_subsingleton.mp h⟩

def fibre_fin_equiv {A : Mat ℤ} (hn : D A ≠ 0)
    (ht : ∀ g : G ℚ, g • rationalize A = rationalize A → g = 1) :
    fibre (rationalize A) ≃ ((p : ↥(support A)) → Fin (mult (rationalize A) p.val)) := by
  refine (product_equiv ht (pSupport A) (outside hn)).trans
    (Equiv.piCongr (pSupport_equiv A) fun p => ?_)
  let : Finite (At (rationalize A) p.val) := At_finite hn p.val
  exact Finite.equivFinOfCardEq (mult_prime (rationalize A) p.val).symm

theorem fibre_finite {A : Mat ℤ} (hn : D A ≠ 0)
    (ht : ∀ g : G ℚ, g • rationalize A = rationalize A → g = 1) :
    (fibre (rationalize A)).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (fibre_fin_equiv hn ht).symm)

theorem fibre_count {A : Mat ℤ} (hn : D A ≠ 0)
    (ht : ∀ g : G ℚ, g • rationalize A = rationalize A → g = 1) :
    Nat.card (fibre (rationalize A)) = ∏ p ∈ support A, mult (rationalize A) p := by
  rw [Nat.card_congr (fibre_fin_equiv hn ht), Nat.card_pi]
  simp only [Nat.card_fin, Finset.prod_coe_sort (f := mult (rationalize A))]

end TwoMarked.Glue

#print axioms TwoMarked.Glue.fibre_count
#print axioms TwoMarked.Glue.fibre_fin_equiv
