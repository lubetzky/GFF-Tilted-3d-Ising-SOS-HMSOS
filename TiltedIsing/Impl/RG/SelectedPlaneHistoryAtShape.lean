-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import Mathlib.Tactic

/-! # Two-source density integrability for a bounded-jet occurrence shape -/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Incoming Steiner mass controls each placed two-source history density and its row variation
when every field-leg direction in the selected occurrence shape has order at most two. -/
theorem selectedPlaneHistoryInputs_at_shape
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (κ : ℝ) (V : PlaneContract.State),
        0 ≤ κ → κ ≤ κ₀ →
        (∀ l, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) l‖ ≤ 1 / 2) →
        PlaneContract.incomingMass (packet7C3SelectedChart P i) g κ V →
        ∀ n m (h : PlaneContract.sector n m) (out : Fin n → SelectedPlaneLeg)
          (col : Fin m → Fin 3) (d : SelectedPlaneShape (m := m) out)
          (H : PlaneContract.histories d),
        (∀ k l, (selectedPlaneDirections (d.legs k l)).length ≤ 2) →
        let D := packet7C3SelectedChart P i
        let A := selectedPlaneOccurrenceFamily d
        let U := selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col
        let dirs := fun k l => selectedPlaneDirections (d.legs k l)
        Integrable
          (fun p : PlacedBlocks d.fields d.sources ×
              (Fin H.1.val.toList.length → ℝ × ℝ) =>
            selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D (g : ℂ) j A d.pick
              (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs H.1.val H.2.val
              (nativePositionHistoryPlacement A d.pick H 0 p.1 p.2))
          ((referenceUV_coefficientProduct U).variation.prod
            (Measure.pi fun _ : Fin H.1.val.toList.length =>
              (volume : Measure (ℝ × ℝ)))) ∧
        IsFiniteMeasure
          (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g : ℂ) j)
            A d.pick H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs
            d.sourceSlots (PlaneContract.anchor h) U (selectedPlaneOccurrenceFactor d)).variation := by
  obtain ⟨B, κ₀, hB, hκ₀, hHistory⟩ := selectedPositionPlaneHistory_integrable P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j κ V hκ hκ₀' hRatio hMass n m h out col d H hDirs
  let D := packet7C3SelectedChart P i
  let A := selectedPlaneOccurrenceFamily d
  let U := selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col
  let dirs := fun k l => selectedPlaneDirections (d.legs k l)
  have hSourceCard : m = ∑ k, d.sources k := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr d.sourceSlots
  have hSourceLe (k : Fin (d.r + 1)) : d.sources k ≤ m := by
    calc
      d.sources k ≤ ∑ l, d.sources l :=
        Finset.single_le_sum (fun l _ => Nat.zero_le (d.sources l)) (Finset.mem_univ k)
      _ = m := hSourceCard.symm
  have hSlots (k : Fin (d.r + 1)) :
      Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨Sum.inl ⟨0, d.fields_positive k⟩⟩
  have hInput (k : Fin (d.r + 1)) :
      IsFiniteMeasure (U k).variation ∧
        (∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y)
          ∂(U k).variation) < ⊤ := by
    have h := hMass j (d.fields k) (d.sources k) (d.fields_even k)
      (d.fields_positive k) (hSourceLe k |>.trans h.2.1) (fun l => d.legs k l)
      (fun a => col (d.sourceSlots.symm ⟨k, a⟩))
    simpa [U, selectedPlaneVertexInput, PlaneContract.prepared, D] using h
  have hU : ∀ k, IsFiniteMeasure (U k).variation := fun k => (hInput k).1
  letI : ∀ k, IsFiniteMeasure (U k).variation := hU
  have hBlack : A.blackVertex = fun k => (d.pick (.inl k)).1 := by
    funext k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
  have hWhite : A.whiteVertex = fun k => (d.pick (.inr (.inl k))).1 := by
    funext k
    have hIndex : k.addNat d.q = Fin.natAdd d.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hSplit : finSumFinEquiv.symm (k.addNat d.q) = Sum.inr k := by
      rw [hIndex]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
    rw [hSplit]
    simp [Equiv.sumAssoc_apply_inl_inr]
  have hPlaced := hHistory i (g : ℂ) j (hRatio j) κ hκ hκ₀' A d.pick hBlack hWhite H 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs hDirs hSlots
    d.sourceSlots (PlaneContract.anchor h) U (selectedPlaneOccurrenceFactor d)
    (fun k => (hInput k).2)
  refine ⟨?_, ?_⟩
  · simpa [A, U, dirs, selectedPlaneOccurrenceFactor, one_mul] using hPlaced
  · exact planeHistoryRow_variation_finite D (g : ℂ) j
      (hRatio j) A d.pick 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      dirs d.sourceSlots (PlaneContract.anchor h) U (selectedPlaneOccurrenceFactor d)
      H (by simpa [A, U, dirs, selectedPlaneOccurrenceFactor, one_mul] using hPlaced)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
