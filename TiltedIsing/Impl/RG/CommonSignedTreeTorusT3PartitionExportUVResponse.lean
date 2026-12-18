-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportResponse
public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVBulkReadout
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTorusVacuumAcceptance

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3
open scoped ENNReal NNReal

local instance partitionUVResponseFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The marked budget and the geometric bound for the ordered correction
give a common UV power series and Taylor majorant on every finite support. -/
theorem uvSource_series_and_tupleBound_of_markedBudget_and_correction
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ B)
    {C : ℝ} (hC : 0 < C)
    (hCorr : ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ C ^ m) :
    (∀ E : Finset CoefficientRgEdge, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.uvSource (E := E)) p 0
      (ENNReal.ofReal (min (σ : ℝ) (1 / (2 * C * ((E.card : ℝ) + 1)))))) ∧
    ∀ m (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun G => T.uvSource (E := G)) e‖ ≤
        (max 1 B.toReal * (σ : ℝ)⁻¹ + C) ^ m := by
  have hFinite := hMarked.trans_lt hB
  refine ⟨T.uvSource_hasPowerSeries_of_correctionBound σ hσ hFinite hC hCorr, ?_⟩
  intro m e
  let G := coefficientRgSourceTupleSupport e
  let v (i : Fin m) : G := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  change ‖coefficientRgSourceTaylorReadout (T.uvSource (E := G)) v‖ ≤ _
  cases m with
  | zero =>
    rw [coefficientRgSourceTaylorReadout_zero_order, T.uvSource_zero, norm_zero, pow_zero]
    exact zero_le_one
  | succ m =>
    rw [T.uvSource_taylor_eq_outer_add_orderedAverage_of_correctionBound σ hσ hFinite hC hCorr v]
    have hMarked' : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤
        ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm ▸ hMarked
    have hOuter := coefficientRgUltraviolet_tuple_le_of_markedNorm T.bulk T.spatialWeight
      T.fieldWeight σ hσ hMarked' e
    let A := max 1 B.toReal * (σ : ℝ)⁻¹
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hOuter' : ‖coefficientRgSourceTaylorReadout
        (coefficientRgFirstStepUltravioletSource T.bulk G) v‖ ≤ A ^ (m + 1) :=
      hOuter.trans (mul_exp_neg_sqrt_le (pow_nonneg hA _) T.spatialWeight.property.le)
    have hAverage := allWord_permAverage_norm_le (m + 1) _
      (fun τ => hCorr (Nat.succ_pos m) (Subtype.val ∘ v ∘ τ))
    refine (norm_add_le _ _).trans ((add_le_add hOuter' hAverage).trans ?_)
    exact pow_add_pow_le hA hC.le (Nat.succ_ne_zero m)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
