-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialMergerMass
import Mathlib.Tactic

/-! # Initial child mass in the coordinates of a fixed source allocation -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- The initial sourced child satisfies the child-mass hypothesis of the
fixed-source channel sum with its first field as pivot and the prescribed
edge type of each label. Only the spatial source offsets are summed. All
jet labels are admitted; the positive orders vanish in the moving
first-step lift (the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepSourceField_fixedTypeChannelMass_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k n : ℕ) (typ : Fin n → Fin 3)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hscale : κ * Real.sqrt s ≤ a.val) :
    let P := {y : Fin (k + 1) → JetLeg × (ℤ × ℤ) // (y 0).2 = 0}
    let W (y : P × (Fin n → ℤ × ℤ)) :=
      let X := Set.range (fun j => rgIntegerDisplacement (y.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (y.2 j))
      ‖coefficientRgSourceTupleReadout
        (fun E A => coefficientRgFirstStepSourceField w p (F := E) A (k + 1)
          (fun j => (y.1.val j).1) (fun j => (y.1.val j).2))
        (fun j => (selectedPatchFourierCoord (y.2 j), typ j))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    let cost := ENNReal.ofReal (min 1 c.val ^ (k + 1) * (ρ : ℝ) ^ n)
    Summable W ∧ (∑' y, W y) ≤
      (cost⁻¹ * ((2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
        (4 * firstBulkSourceMarkedNorm w a c ρ))).toReal := by
  classical
  intro P W cost
  let B := cost⁻¹ * ((2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
    (4 * firstBulkSourceMarkedNorm w a c ρ))
  have hcost : cost ≠ 0 := (ENNReal.ofReal_pos.mpr
    (mul_pos (pow_pos (lt_min one_pos c.property) _) (pow_pos (by exact_mod_cast hρ) _))).ne'
  have hB : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcost)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.natCast_ne_top _)) (ENNReal.mul_ne_top (by norm_num) h.ne)
  let Y := {y : P × (Fin n → ℤ × ℤ) // ∀ j, (y.1.val j).1.2 = JetMultiIndex.zero}
  let Index := (Fin (k + 1) → Fin 4) × ((Fin (k + 1) → ℤ × ℤ) × (Fin n → CoefficientRgEdge))
  let f (u : Index) :=
    if u.2.1 0 = 0 then
      let X := Set.range (fun j => rgIntegerDisplacement (-u.2.1 j)) ∪
        Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (u.2.2 j).1))
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * Metric.diam X))) *
        ENNReal.ofReal ‖coefficientRgSourceTupleReadout
          (fun E A => coefficientRgFirstStepSourceField w p (F := E) A (k + 1)
            (fun j => (u.1 j, JetMultiIndex.zero)) (-u.2.1)) u.2.2‖
    else 0
  have hf : (∑' u, f u) ≤ B := by
    change (∑' u : (Fin (k + 1) → Fin 4) ×
      ((Fin (k + 1) → ℤ × ℤ) × (Fin n → CoefficientRgEdge)), f u) ≤ B
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_prod']
    refine le_trans ?_ (coefficientRgFirstStepSourceField_rootedMergerMass_le_of_markedNorm
      w a c ρ hρ h p k n 0 κ s hκ hs hscale)
    apply ENNReal.tsum_le_tsum
    intro α
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x 0 = 0 <;> simp [f, hx]
  let embed (y : Y) : Index := (fun j => (y.val.1.val j).1.1,
    fun j => -(y.val.1.val j).2, fun j => (selectedPatchFourierCoord (y.val.2 j), typ j))
  have hsource (u : HexCoord) : selectedPatchFourierCoord (selectedPatchFourierCoord u) = u := by
    ext <;> simp [selectedPatchFourierCoord]
  have hinj : Function.Injective embed := by
    intro y z he
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext j
      refine Prod.ext (Prod.ext ?_ ((y.property j).trans (z.property j).symm)) ?_
      · exact congrArg (fun u : Index => u.1 j) he
      · exact neg_injective (congrArg (fun u : Index => u.2.1 j) he)
    · funext j
      have he' := congrArg (fun u : Index => (u.2.2 j).1) he
      change selectedPatchFourierCoord (y.val.2 j) = selectedPatchFourierCoord (z.val.2 j) at he'
      simpa only [hsource] using congrArg selectedPatchFourierCoord he'
  have hW₀ (y) : 0 ≤ W y := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have he (y : Y) : ENNReal.ofReal (W y.val) = f (embed y) := by
    have hj (j : Fin (k + 1)) : ((y.val.1.val j).1.1, JetMultiIndex.zero) =
        (y.val.1.val j).1 := Prod.ext rfl (y.property j).symm
    have hx : (-(fun j => -(y.val.1.val j).2)) = fun j => (y.val.1.val j).2 := by
      funext j
      exact neg_neg _
    simp only [W, f, embed, y.val.1.property, neg_zero, ite_true, neg_neg,
      hsource, hj, hx, ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_comm _ _
  have hout (y : P × (Fin n → ℤ × ℤ)) (hy : ¬ ∀ j, (y.1.val j).1.2 = JetMultiIndex.zero) :
      W y = 0 := by
    have hz (E : Finset CoefficientRgEdge) : (fun A => coefficientRgFirstStepSourceField w p
        (F := E) A (k + 1) (fun j => (y.1.val j).1) (fun j => (y.1.val j).2)) = fun _ => 0 := by
      funext A
      simp [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, hy]
    simp [W, coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout, hz]
  have hsum : (∑' y, ENNReal.ofReal (W y)) ≤ B := by
    have hfull : HasSum (fun y : P × (Fin n → ℤ × ℤ) => ENNReal.ofReal (W y))
        (∑' y, ENNReal.ofReal (W y)) := ENNReal.summable.hasSum
    have hzero (y : P × (Fin n → ℤ × ℤ)) (hy : y ∉ Set.range (Subtype.val : Y → _)) :
        ENNReal.ofReal (W y) = 0 := by
      have hn : ¬ ∀ j, (y.1.val j).1.2 = JetMultiIndex.zero :=
        fun hh => hy ⟨⟨y, hh⟩, rfl⟩
      rw [hout y hn, ENNReal.ofReal_zero]
    have hsub : (∑' y : Y, ENNReal.ofReal (W y.val)) = ∑' y, ENNReal.ofReal (W y) :=
      ((Subtype.val_injective.hasSum_iff hzero).mpr hfull).tsum_eq
    rw [← hsub]
    simp only [he]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hinj f).trans hf
  have hS : Summable W := by
    simpa only [ENNReal.toReal_ofReal (hW₀ _)] using
      ENNReal.summable_toReal (hsum.trans_lt hB.lt_top).ne
  refine ⟨hS, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hW₀ hS] at hsum
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg hW₀)] using
    (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hB).mpr hsum

end TiltedIsing.Impl.RG

end
