import SControl
import SChoose
import SSha
import SRotate
import SFRGrid
import SGlobal
import SFibreCong
import KDNoBoth
import QRPrecision

/-!
# Bounding the orders of Tate–Shafarevich classes

Only a fixed-prime bound and the exponent-one estimate at large primes
are needed. At the local level, a generator of the rotation group avoids
any loss depending on the prime. At the global level, changing the Selmer
representative by a Kummer class has no cost.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

theorem finite_of_control (E E' : ShortCurve)
    (h : ∀ C D : ℕ, 0 < C → 0 < D → ∃ B : ℕ,
      ∀ (ℓ j : ℕ), ∀ [Fact ℓ.Prime], Control E (ℓ^j) C → Control E' (ℓ^j) D →
        ∀ z, Sel E (ℓ^j) z → FullOrder E (ℓ^j) z → ℓ^j ≤ B) : Finite E.model.sha := by
  refine finite_of_probes E ?_ ?_
  · intro ℓ hp
    let : Fact ℓ.Prime := ⟨hp⟩
    obtain ⟨C,hC,hc⟩ := control_fixed E ℓ
    obtain ⟨D,hD,hd⟩ := control_fixed E' ℓ
    obtain ⟨B,hB⟩ := h C D hC hD
    exact ⟨B, fun j => hB ℓ j (hc j) (hd j)⟩
  · obtain ⟨N,hN⟩ := control_large E
    obtain ⟨M,hM⟩ := control_large E'
    obtain ⟨B,hB⟩ := h 1 1 Nat.one_pos Nat.one_pos
    refine ⟨max B (max M N), ?_⟩
    intro ℓ hℓ hp
    let : Fact ℓ.Prime := ⟨hp⟩
    have hw := hB ℓ 1
    rw [pow_one] at hw
    exact fun z hz ho => (show B < ℓ by omega).not_ge
      (hw (hN ℓ (by omega)) (hM ℓ (by omega)) z hz ho)

variable {E : ShortCurve} {H : Subgroup GQ} [H.Normal]
  {m ℓ j p L C : ℕ} {z : GQ → Tate.Points E.model}

theorem FullOrder.adjusted [hp : Fact ℓ.Prime]
    (h : FullOrder E (ℓ^j) z) (a : ℕ) (r : ℤ) (T : Tate.Points E.model)
    (hs : Sel E (ℓ^j) (fun g => a • z g + r • (Tate.act E.model g T - T)))
    (hc : Control E (ℓ^j) C) (hr : Rotates E (ℓ^j) L) :
    ∃ x ∈ H, Quiet E (ℓ^j) x ∧ ℓ^j ∣ (C * H.index * L * a) *
      addOrderOf (a • z (cc*x*(cc*x)) + r • (Tate.act E.model (cc*x*(cc*x)) T - T)) := by
  let w := fun g => a • z g + r • (Tate.act E.model g T - T)
  obtain ⟨g,qg,X,_,hx⟩ := measure hp.out hc hs.test
  have ha : ℓ^j ∣ (C * addOrderOf (w g)) * a := by
    apply h.shift (U := r • T) _ X
    intro u
    rw [map_zsmul, ← zsmul_sub]
    exact hx u
  rw [show C * addOrderOf (w g) * a = C * a * addOrderOf (w g) by ring] at ha
  rw [show C * H.index * L * a = C * a * H.index * L by ring]
  exact detect hr (fun _ : H => rfl) hs.test qg rfl ha

theorem FullOrder.initial [hp : Fact ℓ.Prime] (h : FullOrder E (ℓ^j) z) (hs : Sel E (ℓ^j) z)
    (hc : Control E (ℓ^j) C) (hr : Rotates E (ℓ^j) L) :
    ∃ x ∈ H, Quiet E (ℓ^j) x ∧ ℓ^j ∣ (C * H.index * L) * addOrderOf (z (cc*x*(cc*x))) := by
  obtain ⟨g,qg,X,_,hx⟩ := measure hp.out hc hs.test
  exact detect hr (fun _ : H => rfl) hs.test qg rfl (h _ X hx)

omit [H.Normal] in
theorem generator [hp : Fact p.Prime] {δ : H →* Multiplicative (ZMod (p+1))}
    (h : FullRotation δ) : ∃ i : H, Inr p i ∧ (δ i).toAdd.val = 1 := by
  obtain ⟨i,hi,he⟩ := h 1
  refine ⟨i,hi,?_⟩
  have : 1 < p+1 := Nat.lt_succ_of_le hp.out.one_lt.le
  rw [he, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt this]

theorem order_pos {P : Tate.Points E.model} (hm : 0 < m) (h : m • P = 0) :
    0 < addOrderOf P :=
  Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h) hm

#print axioms finite_of_control
#print axioms FullOrder.adjusted
#print axioms FullOrder.initial
#print axioms generator
end PrimeTwists.ShaProof
