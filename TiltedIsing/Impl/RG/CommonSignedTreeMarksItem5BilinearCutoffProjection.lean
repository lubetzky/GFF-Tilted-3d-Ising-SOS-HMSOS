-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearPinnedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressObservation

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
import Mathlib.Tactic

/-! # Project the original bilinear cutoff from complete field rows -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- The bilinear numerator and divisor mark restrict the same original
complete field addresses to the selected two-leg positions. The absolute
divisor factors occur outside the complete signed Wick coefficients. -/
theorem cutoffMass_addressBilinear_eq_fieldRows {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    (F : Item5Cutoff) (weight : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let a : Fin 2 → Fin 4 := ![jetBlackLabel v, jetWhiteLabel w]
    let S (x : Fin 2 → Pt) : Item5RemainderSlot :=
      ⟨[e], 2, fun i => (a i, JetMultiIndex.zero), fun i => x i + anchor e⟩
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    (addressBilinear X Y j e v w).cutoffMass F weight =
      ∑ x ∈ F.2,
        (‖(1 + Y.outgoing j)⁻¹‖ₑ *
          (X.addressFieldMarks Y j (S x) old new marked).cutoffMass F weight +
        ‖(1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹‖ₑ *
          (X.addressFieldRows j (S x) old).cutoffMass F weight) := by
  intro a S old new marked
  simp only [addressBilinear, Item5BilinearMark.window, Item5AddressFamily.cutoffMass_bind,
    Finset.sum_sigma, Finset.sum_disjSum, Item5PrimitivePrefix.addressFieldMarks,
    Item5PrimitivePrefix.addressFieldRows, Item5AddressFamily.cutoffMass_scale,
    Item5RemainderSlot.exteriorProbe, S, a, Function.comp_apply, enorm_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    first | rfl | ac_rfl

/-- Bound the complete bilinear cutoff using the two actual source-pinned
field masses. The old row and the numerator change share the same
weights and the same endpoint restriction. -/
theorem cutoffMass_addressBilinear_le_of_fieldMass {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    (F : Item5Cutoff) (weight : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let N (p : Item5RemainderSlot) := (X.addressFieldMarks Y j p old new marked).cutoffMass F weight
    let O (p : Item5RemainderSlot) := (X.addressFieldRows j p old).cutoffMass F weight
    ENNReal.ofReal (b ^ 2 / 2) * (addressBilinear X Y j e v w).cutoffMass F weight ≤
      ‖(1 + Y.outgoing j)⁻¹‖ₑ * item5SourceAddressMassAtPin N κ b s t 0 (anchor e) +
      ‖(1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹‖ₑ *
        item5SourceAddressMassAtPin O κ b s t 0 (anchor e) := by
  intro s t old new marked N O
  let a : Fin 2 → Fin 4 := ![jetBlackLabel v, jetWhiteLabel w]
  let f (x : Fin 2 → Pt) : Item5RemainderSlot :=
    ⟨[e], 2, fun i => (a i, JetMultiIndex.zero), fun i => x i + anchor e⟩
  let g := ENNReal.ofReal (b ^ 2 / 2)
  let y := ‖(1 + Y.outgoing j)⁻¹‖ₑ
  let d := ‖(1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹‖ₑ
  rw [cutoffMass_addressBilinear_eq_fieldRows X Y j e v w F weight]
  change g * (∑ x ∈ F.2, (y * N (f x) + d * O (f x))) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  rw [mul_left_comm g y, mul_left_comm g d]
  apply add_le_add
  · exact mul_le_mul_right ((mul_le_mul_right (ENNReal.sum_le_tsum _) g).trans
      (item5SourceAddressMassAtPin_bilinear_le N κ b s t hκ hb e a)) _
  · exact mul_le_mul_right ((mul_le_mul_right (ENNReal.sum_le_tsum _) g).trans
      (item5SourceAddressMassAtPin_bilinear_le O κ b s t hκ hb e a)) _

end TiltedIsing.Impl.RG.Packet3.Item5Observation
