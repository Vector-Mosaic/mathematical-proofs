import DistinguishedExponent

open Finset
open scoped Classical
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 1000000

abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def Shape.code (q : Shape) : Code := (q.n₀,q.n₁,q.n₂,q.n₃,q.n₄,q.n₅,q.n₆)
def ofCode (z : Code) : Shape :=
  ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2⟩

def shelf (m : ℕ) :=
  range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m ×ˢ range m

structure Window (H : ℝ) (M : ℕ) : Prop where
  h : 1 < H
  large : 576*C ≤ H
  room : ∀ n : ℕ, dy n ≤ H^12 → n < M

variable {q : Shape} {H t : ℝ} {M : ℕ}

theorem Window.contains (hw : Window H M) (ht : t ≤ 7/2) (hh : 288 < scale H t)
    (hq : q.Compatible (root H) (scale H t)) : q.code ∈ shelf M := by
  obtain ⟨hc,hs,hu,hr,hb⟩ := hq
  have hp := zero_lt_one.trans hw.h
  have hk := top_one hh
  have hl := root_one hw.h.le
  have hl' : root H ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hw.h.le (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one H)
  have hk' : scale H t ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hw.h.le (show t/2-1 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one H)
  have hL : wide (root H) (scale H t) ≤ H^12 := by
    have hp' := C_pos
    calc
      _ = 576*C * scale H t * root H := by unfold wide top; ring
      _ ≤ H*H*H := by gcongr; exact hw.large
      _ = H^3 := by ring
      _ ≤ H^12 := pow_le_pow_right₀ hw.h.le (by norm_num)
  have htop : top (scale H t) ≤ wide (root H) (scale H t) := by
    have u := mul_le_mul C_one hl zero_le_one C_pos.le
    unfold wide
    linarith [mul_le_mul_of_nonneg_left u (zero_le_one.trans hk)]
  have sm : H ≤ H^12 := by simpa using pow_le_pow_right₀ hw.h.le (by norm_num : 1 ≤ 12)
  have ca : q.A ≤ wide (root H) (scale H t) :=
    (le_mul_of_one_le_right (dy_pos _).le hb.s_one).trans hb.sa
  have cb : q.B ≤ wide (root H) (scale H t) :=
    (le_mul_of_one_le_right (dy_pos _).le hb.t_one).trans hb.tb
  have cd : q.D ≤ wide (root H) (scale H t) :=
    (le_mul_of_one_le_right (dy_pos _).le hb.r_one).trans hb.rd
  have rr := hl'.trans sm
  simp only [shelf,Shape.code,mem_product,mem_range]
  exact ⟨hw.room _ (hc.trans (htop.trans hL)),hw.room _ (hs.trans rr),
    hw.room _ (hu.trans rr),hw.room _ (hr.trans rr),hw.room _ (ca.trans hL),
    hw.room _ (cb.trans hL),hw.room _ (cd.trans hL)⟩

theorem Window.count (hw : Window H M) (ht : t ≤ 7/2) (hh : 288 < scale H t)
    (S : Finset Label) (hs : ∀ l ∈ S, ∃ (i : Fin 3) (q : Shape),
      many q (root H) (scale H t) (rotate i l)) :
    (S.card:ℝ) ≤ 3*(M:ℝ)^7 * (lead * H^(exponent t)) := by
  let : Nonempty Shape := ⟨⟨0,0,0,0,0,0,0⟩⟩
  choose! f g hf using hs
  let F := fun x => (f x,(g x).code)
  have sub : S.image F ⊆ univ ×ˢ shelf M := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _,hw.contains ht hh (hf x hx).1⟩
  have card : ((S.image F).card:ℝ) ≤ 3*(M:ℝ)^7 := by
    apply le_trans (Nat.cast_le.mpr (card_le_card sub))
    simp [shelf]
    ring_nf
    exact le_rfl
  have hp := zero_lt_one.trans hw.h
  have := lead_pos
  apply byImage S F (by positivity) card
  rintro ⟨i,k⟩ hk
  let q := ofCode k
  let U := S.filter (fun x => F x = (i,k))
  have hu : ∀ x ∈ U, many q (root H) (scale H t) (rotate i x) := by
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    have hi := congrArg Prod.fst he
    have hg : g x = q := congrArg (fun r : Fin 3 × Code => ofCode r.2) he
    have := hf x hx'
    change f x = i at hi
    rw [hg,hi] at this
    exact this
  obtain ⟨x,hx,he⟩ := mem_image.mp hk
  have hq := (hu x (mem_filter.mpr ⟨hx,he⟩)).1
  have hmass : 0 < q.mass :=
    mul_pos (mul_pos (sq_pos_of_pos (dy_pos _)) (sq_pos_of_pos (dy_pos _)))
      (sq_pos_of_pos (dy_pos _))
  exact (mul_le_mul_iff_left₀ hmass).mp
    ((fibre_mass U (root_one hw.h.le) hh i hq hu).trans (cost_power hw.h ht hh hq))

end TwoMarked.Distinguished
