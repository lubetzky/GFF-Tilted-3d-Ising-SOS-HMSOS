-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshAllocatedInput
import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs
import Mathlib.Tactic

/-! # Sourced allocation prices for the final scalar switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The sourced allocations in the scalar birth, including a child
carrying every source, use the corresponding final-depth cap. -/
theorem packet9_vacuumBirthAllocatedSource_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (P Q : Item5PrescribedExpansion D) (J l j : ℕ)
    (hj : j + 1 = J + l) (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 1) → Fin r) (k i : Fin r) (hi : i ∈ Set.range owner)
    {κWide ρ c₁ cΓ M κ b τ a₀ C N θ K L₀ L₁ : ℝ}
    (hκ : 0 ≤ κ) (hb₀ : 0 ≤ b) (hC : 0 ≤ C) (ha₀ : 0 ≤ a₀)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (side : ℕ → ℝ) (hside : ∀ q, 0 ≤ side q)
    (hK : ∀ q ≤ m, side q + L₀ ≤ K ∧ 18 * a₀ * side q + L₁ ≤ K)
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hA : ∀ i, Summable (fun e => ‖A i e‖) ∧ (∑' e, ‖A i e‖) ≤ N) :
    let d := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
    let Z := if i < k then Y else X
    let H (T : Item5PrimitivePrefix D) : Hist d := fun a => T.history a.val
    let s := infraredScale D.shell d
    let U := if i = k then packet9FreshSelectedCover X Y d F τ
      else packet9SourcedCutoffInput (D := D) (H Z) (Z.source d) F τ (fun _ => True) (Z.addressRemainder d)
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1 / 4) ^ l
    let capAt q := ENNReal.ofReal (w q (some 0) * side q)
    (∀ e v v', ‖Z.source d e v v'‖ ≤ C) → ‖1 + KernelChart.z (H Z)‖ ≤ 2 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a₀ * N ≤ L₁ * decay (1 / 4) ^ l →
    (∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) p,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ d (some p) ≤ capAt q) →
    packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤
      ENNReal.ofReal (w ((item5AllocationSlots owner i).length - 1) (if i = k then none else some 0) * K) := by
  intro d X Y Z H s U w capAt hΓSrc hzSrc hLocal hBirthLocal hIn
  let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  let q := (item5AllocationSlots owner i).length - 1
  let T := packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
  have hg₀ : 0 ≤ g := by unfold g; positivity
  let a := a₀ * decay (1 / 32) ^ d
  have ha : 0 ≤ a := mul_nonneg ha₀ (pow_nonneg (decay_pos _).le _)
  have htime : decay (1 / 32) ^ d ≤ g := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (J : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show J ≤ j + 1 by omega)
    linarith only [hd]
  have haG : a ≤ a₀ * g := mul_le_mul_of_nonneg_left htime ha₀
  have hw q t : 0 ≤ w q t := by
    have hsJ : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hsJ.le _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  have hwg q : w q none = g * w q (some 0) := by
    unfold w packet9RouteBSubwordWeight g
    simp only [Option.isNone_none, Option.isNone_some, ite_true, ite_false, Bool.false_eq_true, mul_one]
    ring
  have hqle : q ≤ m := by
    have hl := Fintype.card_le_of_injective _ (packet9_item5AllocationSlots_strictMono owner i).injective
    simp only [Fintype.card_fin] at hl
    unfold q
    omega
  have hT : T ≤ if i = k then ENNReal.ofReal (w q none * (18 * a₀ * side q + if q = 0 then L₁ else 0))
      else ENNReal.ofReal (w q (some 0) * (side q + if q = 0 then L₀ else 0)) := by
    have ht := packet9_freshAllocatedSource_le_of_subwordCaps P Q j F A owner k i hi hκ hb₀ hC hD hA capAt hIn
      hΓSrc hzSrc
    change T ≤ _ at ht
    by_cases hik : i = k
    · rw [ite_eq_left hik] at ht ⊢
      have hratio : ENNReal.ofReal (18 * a) * capAt q ≤ ENNReal.ofReal (w q none * (18 * a₀ * side q)) := by
        unfold capAt
        rw [← ENNReal.ofReal_mul (by positivity [ha])]
        apply ENNReal.ofReal_le_ofReal
        rw [hwg]
        calc
          _ ≤ (18 * (a₀ * g)) * (w q (some 0) * side q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haG (by norm_num))
              (mul_nonneg (hw q _) (hside q))
          _ = _ := by ring
      have hloc : (if q = 0 then ENNReal.ofReal
          ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a * N) else 0) ≤
            ENNReal.ofReal (w q none * (if q = 0 then L₁ else 0)) := by
        by_cases hq : q = 0
        · simp only [hq, ite_true]
          apply ENNReal.ofReal_le_ofReal
          have hw0 : w 0 none = g * decay (1 / 4) ^ l := by
            simp [w, packet9RouteBSubwordWeight, g]
          rw [hw0]
          calc
            _ ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * (a₀ * g) * N := by
              have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
              have hN : 0 ≤ N := (tsum_nonneg fun e => norm_nonneg (A 0 e)).trans (hA 0).2
              gcongr
            _ = ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a₀ * N) * g := by ring
            _ ≤ _ := by
              rw [show g * decay (1 / 4) ^ l * L₁ = L₁ * decay (1 / 4) ^ l * g by ring]
              exact mul_le_mul_of_nonneg_right hBirthLocal hg₀
        · simp only [hq, ite_false, mul_zero, ENNReal.ofReal_zero, le_refl]
      refine ht.trans ((add_le_add hloc hratio).trans ?_)
      rw [← ENNReal.ofReal_add (by split <;> positivity [hw q none]) (by positivity [hw q none, hside q]),
        add_comm, ← mul_add]
    · rw [ite_eq_right hik] at ht ⊢
      have hloc : (if q = 0 then ENNReal.ofReal
          (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0) ≤
            ENNReal.ofReal (w q (some 0) * (if q = 0 then L₀ else 0)) := by
        by_cases hq : q = 0
        · simp only [hq, ite_true]
          apply ENNReal.ofReal_le_ofReal
          simpa [w, packet9RouteBSubwordWeight, mul_comm L₀] using hLocal
        · simp only [hq, ite_false, mul_zero, ENNReal.ofReal_zero, le_refl]
      refine ht.trans ((add_le_add le_rfl hloc).trans ?_)
      unfold capAt
      rw [← ENNReal.ofReal_add (mul_nonneg (hw q _) (hside q))
        (by split <;> positivity [hw q (some 0)]), ← mul_add]
  refine hT.trans ?_
  change _ ≤ ENNReal.ofReal (w q (if i = k then none else some 0) * K)
  by_cases he : i = k
  · simp only [he, ite_true]
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw q none))
    have hloc : (if q = 0 then L₁ else 0) ≤ L₁ := by split <;> first | exact le_rfl | assumption
    exact (add_le_add le_rfl hloc).trans (hK q hqle).2
  · simp only [he, ite_false]
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw q (some 0)))
    have hloc : (if q = 0 then L₀ else 0) ≤ L₀ := by split <;> first | exact le_rfl | assumption
    exact (add_le_add le_rfl hloc).trans (hK q hqle).1

/-- The covariance switch uses the new unmarked precursor on every
sourced slot, including the allocation with just one child. -/
theorem packet9_vacuumBirthCovarianceSource_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (P Q : Item5PrescribedExpansion D) (J l j : ℕ)
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 1) → Fin r) (i : Fin r) (hi : i ∈ Set.range owner)
    {κ b τ C N θ K L₀ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C) (hL₀ : 0 ≤ L₀)
    (side : ℕ → ℝ) (hside : ∀ q, 0 ≤ side q) (hK : ∀ q ≤ m, side q + L₀ ≤ K)
    (hA : ∀ i, Summable (fun e => ‖A i e‖) ∧ (∑' e, ‖A i e‖) ≤ N) :
    let d := j + 1
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
    let H : Hist d := fun a => Y.history a.val
    let s := infraredScale D.shell d
    let U := packet9SourcedCutoffInput (D := D) H (Y.source d) F τ (fun _ => True) (Y.addressRemainder d)
    let w q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    (∀ e v v', ‖Y.source d e v v'‖ ≤ C) → ‖1 + KernelChart.z H‖ ≤ 2 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)),
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ d (some (d+2)) ≤ ENNReal.ofReal (w q * side q)) →
    packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤
      ENNReal.ofReal (w ((item5AllocationSlots owner i).length - 1) * K) := by
  intro d Y H s U w hΓ hζ hLocal hIn
  let q := (item5AllocationSlots owner i).length - 1
  have hqle : q ≤ m := by
    have hn := Fintype.card_le_of_injective _ (packet9_item5AllocationSlots_strictMono owner i).injective
    simp only [Fintype.card_fin] at hn
    unfold q
    omega
  have hw n : 0 ≤ w n := by
    have hsJ : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    exact mul_nonneg (Real.rpow_nonneg hsJ.le _) (pow_nonneg (decay_pos _).le _)
  have h := packet9_untouchedAllocatedSource_le_of_subwordCaps Q P j (d+2) F A owner i hi
    hκ hb hC (fun q => ENNReal.ofReal (w q * side q)) hA hIn
  dsimp only at h
  have hd : min (d+1) (j+2) = d+1 := by unfold d; simp
  have hread : packet9TestedPositiveCoverMass U
      (fun k => A (item5AllocationSlotsEquiv owner i k).val) κ b s ≤
      ENNReal.ofReal (w q * side q) +
        if q = 0 then ENNReal.ofReal
          (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0 := by
    simpa only [hd, U, H, Y, s, q] using h
      (by simpa only [hd, Y, d] using hΓ)
      (by simpa only [hd, Y, d, H] using hζ)
  change _ ≤ ENNReal.ofReal (w q * K)
  have hloc : (if q = 0 then ENNReal.ofReal
      (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0) ≤
        ENNReal.ofReal (w q * L₀) := by
    by_cases hq : q = 0
    · simpa [hq, w, packet9RouteBSubwordWeight, mul_comm L₀] using ENNReal.ofReal_le_ofReal hLocal
    · simp [hq]
  refine hread.trans ((add_le_add le_rfl hloc).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (hw q) (hside q)) (mul_nonneg (hw q) hL₀), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK q hqle) (hw q))

end TiltedIsing.Impl.RG.Weak51
end
