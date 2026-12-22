import OrdinaryAlgebra
import FrequencyVolume

/-!
# The number of exceptional rows and the size of the row invariant

The weight of a row here is the ordinary number of b-values. No such
estimate by itself controls a sum weighted by Selmer orders.
-/

noncomputable section
namespace TwoMarked.Ordinary
open Finset Polynomial Frequency

abbrev Row := ℤ × ℤ × ℤ

def rowSet (H : ℕ) := box H ×ˢ hex (H^2)
def rowValue (x : Row) := exceptional x.1 x.2.1 x.2.2
def label (x : Row) (b : ℤ) : Label := (x.1,b,x.2.1,x.2.2)

theorem row_sum (H : ℕ) (P : Label → Prop) [DecidablePred P] :
    ((raw H).filter P).card =
      ∑ x ∈ rowSet H, ((box (H^3)).filter (fun b => P (label x b))).card := by
  rw [card_filter, raw, rowSet, sum_product, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product, sum_comm]
  exact sum_congr rfl (fun y _ => (card_filter _ _).symm)

def exceptionalPoly (u v : ℤ) : ℤ[X] :=
  C (-1) * X^8 + (-288*X^4*C u + 6912*X^2*C v + 6912*(C u)^2)

theorem deg_exceptionalPoly (u v : ℤ) : (exceptionalPoly u v).natDegree = 8 := by
  unfold exceptionalPoly
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · rw [natDegree_C_mul (by norm_num : (-1:ℤ) ≠ 0), natDegree_X_pow]
  · rw [natDegree_C_mul (by norm_num : (-1:ℤ) ≠ 0), natDegree_X_pow]
    suffices h : _ ≤ 7 from Nat.lt_succ_of_le h
    compute_degree!

theorem eval_exceptionalPoly (a u v : ℤ) : (exceptionalPoly u v).eval a = factor a u v := by
  simp [exceptionalPoly, factor]
  ring

theorem factor_rows (A : Finset ℤ) (u v : ℤ) :
    (A.filter (fun a => factor a u v = 0)).card ≤ 8 := by
  let f := exceptionalPoly u v
  have hd : f.natDegree = 8 := deg_exceptionalPoly u v
  have hn : f ≠ 0 := by intro h; simp [h] at hd
  refine (card_le_card (t := f.roots.toFinset) ?_).trans
    (f.roots.toFinset_card_le.trans ((card_roots' f).trans hd.le))
  intro a ha
  rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
  exact (eval_exceptionalPoly a u v).trans (mem_filter.mp ha).2

theorem diagonal_rows (H : ℕ) :
    ((hex (H^2)).filter (fun x => diagonal x.1 x.2 = 0)).card ≤ (2*H^2+1)*3 := by
  let P := fun z : ℤ × ℤ => diagonal z.1 z.2 = 0
  have hsubset : (hex (H^2)).filter P ⊆ (box (H^2) ×ˢ box (H^2)).filter P :=
    filter_subset_filter _ (filter_subset _ _)
  refine (card_le_card hsubset).trans ?_
  rw [card_filter, sum_product, ← card_box]
  apply le_trans (sum_le_card_nsmul _ _ 3 ?_) (by simp)
  intro r _
  rw [← card_filter]
  refine (card_le_card (t := ({r,-2*r,-r/2} : Finset ℤ)) ?_).trans ?_
  · intro s hs
    have hz := (mem_filter.mp hs).2
    simp only [diagonal, mul_eq_zero] at hz
    simp only [mem_insert, mem_singleton]
    omega
  · exact (card_insert_le ..).trans (by have := card_insert_le (-2*r) ({-r/2} : Finset ℤ); rw [card_singleton] at this; omega)

theorem hex_size {H : ℕ} (hH : 1 ≤ H) : (hex (H^2)).card ≤ 7*H^4 := by
  rw [card_hex]
  have h := Nat.pow_le_pow_right hH (show 2 ≤ 4 by decide)
  nlinarith [show 1 ≤ H^4 by exact Nat.one_le_pow _ _ hH]

theorem row_size {H : ℕ} (hH : 1 ≤ H) : (rowSet H).card ≤ 21*H^5 := by
  rw [rowSet, card_product, card_box]
  calc
    _ ≤ 3*H * (7*H^4) := Nat.mul_le_mul (by omega) (hex_size hH)
    _ = _ := by ring

theorem exceptional_rows {H : ℕ} (hH : 1 ≤ H) :
    ((rowSet H).filter (fun x => rowValue x = 0)).card ≤ 83*H^4 := by
  let A := (rowSet H).filter (fun x => factor x.1 (u x.2.1 x.2.2) (v x.2.1 x.2.2) = 0)
  let B := box H ×ˢ (hex (H^2)).filter (fun x => diagonal x.1 x.2 = 0)
  have hf : A.card ≤ (hex (H^2)).card * 8 := by
    unfold A
    rw [card_filter, rowSet, sum_product, sum_comm]
    apply le_trans (sum_le_card_nsmul _ _ 8 ?_) (by simp)
    intro rs _
    rw [← card_filter]
    exact factor_rows (box H) (u rs.1 rs.2) (v rs.1 rs.2)
  refine le_trans (card_le_card (t := A ∪ B) ?_) ?_
  · intro x hx
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    unfold rowValue exceptional at h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h1⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp hm).1,
        mem_filter.mpr ⟨(mem_product.mp hm).2,h2⟩⟩)
  · refine (card_union_le _ _).trans ?_
    unfold B
    rw [card_product, card_box]
    have h2 : 1 ≤ H^2 := Nat.one_le_pow _ _ hH
    calc
      _ ≤ 7*H^4*8 + (3*H)*(3*H^2*3) := Nat.add_le_add
          (hf.trans (Nat.mul_le_mul_right _ (hex_size hH)))
          (Nat.mul_le_mul (by omega) ((diagonal_rows H).trans (by omega)))
      _ ≤ _ := by nlinarith [Nat.pow_le_pow_right hH (show 3 ≤ 4 by decide)]

theorem exceptional_size {H : ℕ} {a r s : ℤ} (hx : (a,r,s) ∈ rowSet H) :
    (exceptional a r s).natAbs ≤ 2000000 * H^14 := by
  obtain ⟨ha,hz⟩ := mem_product.mp hx
  replace ha := mem_box.mp ha
  obtain ⟨hr,hs,hh⟩ := mem_hex.mp hz
  dsimp only at ha hr hs hh
  have hu : (u r s).natAbs ≤ 3*H^4 := by
    refine (Int.natAbs_add_le ..).trans ((Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans ?_)
    simp only [Int.natAbs_mul]
    calc
      _ ≤ H^2*H^2 + H^2*H^2 + H^2*H^2 := by gcongr
      _ = _ := by ring
  have hv : (v r s).natAbs ≤ H^6 := by
    simp only [v, Int.natAbs_neg, Int.natAbs_mul]
    calc
      _ ≤ H^2*H^2*H^2 := by gcongr
      _ = _ := by ring
  have hf : (factor a (u r s) (v r s)).natAbs ≤ 70000 * H^8 := by
    unfold factor
    refine (Int.natAbs_add_le ..).trans ((Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans ?_)
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _).trans ?_
    simp only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul,
      show (288:ℤ).natAbs = 288 from rfl, show (6912:ℤ).natAbs = 6912 from rfl]
    calc
      _ ≤ H^8 + 288*H^4*(3*H^4) + 6912*H^2*H^6 + 6912*(3*H^4)^2 := by gcongr
      _ = 69985*H^8 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hd : (diagonal r s).natAbs ≤ 18 * H^6 := by
    rw [diagonal, Int.natAbs_mul, Int.natAbs_mul]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Int.natAbs_sub_le ..) (Int.natAbs_add_le ..))
      (Int.natAbs_add_le ..)).trans ?_
    simp only [Int.natAbs_mul, show (2:ℤ).natAbs = 2 from rfl]
    calc
      _ ≤ (H^2+H^2)*(2*H^2+H^2)*(H^2+2*H^2) := by gcongr
      _ = _ := by ring
  rw [exceptional, Int.natAbs_mul]
  calc
    _ ≤ (70000*H^8)*(18*H^6) := Nat.mul_le_mul hf hd
    _ = 1260000 * H^14 := by ring
    _ ≤ _ := by gcongr; norm_num

end TwoMarked.Ordinary
