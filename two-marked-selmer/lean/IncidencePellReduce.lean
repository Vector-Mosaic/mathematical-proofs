import IncidencePellPrimitive
import IncidenceRoots

/-! # Allowing arbitrary common factors

The square of the common factor divides the norm, and every divisor of
the reduced norm is still a divisor of the original norm. Thus two
ordinary divisor counts suffice for the whole arithmetic loss. -/

noncomputable section
namespace TwoMarked.Incidence.Pell
open Finset

def common (z : ℤ × ℤ) := z.1.gcd z.2
def reduce (z : ℤ × ℤ) : ℤ × ℤ := (z.1 / (common z : ℤ), z.2 / (common z : ℤ))

theorem reconstruct (z : ℤ × ℤ) :
    (common z:ℤ) * (reduce z).1 = z.1 ∧ (common z:ℤ) * (reduce z).2 = z.2 :=
  ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _), Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)⟩

private theorem recover {z w : ℤ × ℤ} (hg : common z = common w) (he : reduce z = reduce w) :
    z = w := by
  have h := reconstruct z
  rw [hg,he,(reconstruct w).1,(reconstruct w).2] at h
  exact (Prod.ext h.1 h.2).symm

private theorem reduced_coprime (z : ℤ × ℤ) (hz : common z ≠ 0) :
    IsCoprime (reduce z).1 (reduce z).2 := by
  refine ⟨z.1.gcdA z.2,z.1.gcdB z.2,?_⟩
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hz)
  rw [mul_add,mul_left_comm _ _ (reduce z).1,mul_left_comm _ _ (reduce z).2,
    (reconstruct z).1,(reconstruct z).2,mul_one]
  simpa only [common,mul_comm] using (Int.gcd_eq_gcd_ab z.1 z.2).symm

private theorem reduced_size (z : ℤ × ℤ) (hz : common z ≠ 0) : size (reduce z) ≤ size z := by
  apply (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)).trans
  have h₁ := congrArg Int.natAbs (reconstruct z).1
  have h₂ := congrArg Int.natAbs (reconstruct z).2
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h₁ h₂
  rw [size,mul_add,h₁,h₂]
  exact le_rfl

theorem scaled_norm {d n : ℤ} {z : ℤ × ℤ} (he : z.1^2-d*z.2^2 = n) :
    n = (common z:ℤ)^2 * ((reduce z).1^2 - d*(reduce z).2^2) := by
  rw [mul_sub,← mul_pow,mul_left_comm _ d,← mul_pow,(reconstruct z).1,(reconstruct z).2,he]

private theorem one_gcd {d n : ℤ} (hd : d ≠ 0) (hsq : Squarefree d.natAbs) (hn : n ≠ 0)
    (m g : ℕ) (S : Finset (ℤ × ℤ))
    (hs : ∀ z ∈ S, size z < 2^m ∧ z.1^2-d*z.2^2 = n ∧ common z = g) :
    S.card ≤ 9*m*(n.natAbs.divisors.card*2) := by
  rcases S.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · simp [h]
  have hg := scaled_norm (hs z hz).2.1
  rw [(hs z hz).2.2] at hg
  let q := n / (g:ℤ)^2
  have hg0 := left_ne_zero_of_mul (hg ▸ hn : (g:ℤ)^2 * _ ≠ 0)
  have hg' : g ≠ 0 := by intro he; rw [he] at hg0; simp at hg0
  have hnq : (g:ℤ)^2*q = n := Int.mul_ediv_cancel' ⟨_,hg⟩
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hnq ▸ hn : (g:ℤ)^2 * q ≠ 0)
  let : NeZero q.natAbs := ⟨Int.natAbs_ne_zero.mpr hq0⟩
  have hi : Set.InjOn reduce ↑S :=
    fun x hx y hy => recover ((hs x hx).2.2.trans (hs y hy).2.2.symm)
  rw [← card_image_iff.mpr hi]
  have hb : (S.image reduce).card ≤ 9*m*Nat.card (Residue d q) := by
    apply primitive hd hq0
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hsize,hyn,hgy⟩ := hs y hy
    have hyp : common y ≠ 0 := hgy ▸ hg'
    refine ⟨(reduced_size y hyp).trans_lt hsize,reduced_coprime y hyp,?_⟩
    apply mul_left_cancel₀ hg0
    rw [hnq, ← hgy, ← scaled_norm hyn]
  apply hb.trans
  apply Nat.mul_le_mul_left
  apply (Roots.divisor_count q.natAbs d hsq).trans
  apply Nat.mul_le_mul_right
  apply card_le_card (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hn) _)
  exact Int.natAbs_dvd_natAbs.mpr ⟨_,by rw [mul_comm,hnq]⟩

theorem squarefree_bound {d n : ℤ} (hd : d ≠ 0) (hsq : Squarefree d.natAbs) (hn : n ≠ 0)
    (m : ℕ) (S : Finset (ℤ × ℤ))
    (hs : ∀ z ∈ S, size z < 2^m ∧ z.1^2-d*z.2^2 = n) :
    S.card ≤ 18*m*n.natAbs.divisors.card^2 := by
  have hg : Set.MapsTo common ↑S ↑n.natAbs.divisors := by
    intro z hz
    have hs' := scaled_norm (hs z hz).2
    apply Nat.mem_divisors.mpr
    refine ⟨Int.natCast_dvd.mp ?_, Int.natAbs_ne_zero.mpr hn⟩
    rw [hs']
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) _
  rw [card_eq_sum_card_fiberwise hg]
  refine (sum_le_card_nsmul _ _ (9*m*(n.natAbs.divisors.card*2)) ?_).trans ?_
  · intro g _
    apply one_gcd hd hsq hn m g
    intro z hz
    obtain ⟨hmem,he⟩ := mem_filter.mp hz
    exact ⟨(hs z hmem).1,(hs z hmem).2,he⟩
  · rw [smul_eq_mul]
    exact le_of_eq (by ring)

end TwoMarked.Incidence.Pell

#print axioms TwoMarked.Incidence.Pell.squarefree_bound

