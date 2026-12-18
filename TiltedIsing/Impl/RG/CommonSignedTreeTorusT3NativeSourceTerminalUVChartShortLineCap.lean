-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ENNReal

/-- The line used by the smooth UV short allocation sum has row mass
at most eight times the planar weighted mass times the slot price. -/
theorem vacuumShortSupportLine_weightedPrice_row_le
    (T : RGTorusShape) (mass : HexCoord → ℝ) (hm₀ : ∀ d, 0 ≤ mass d)
    (hm : Summable mass) {K L : ℝ} (hK : 0 ≤ K)
    (hL : (∑' d, mass d) ≤ L)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' y, ENNReal.ofReal K * (2 * vacuumShortSupportLine T mass x y)) ≤
      ENNReal.ofReal (8 * K * L) := by
  have hMass : 0 ≤ ∑' d, mass d := tsum_nonneg hm₀
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  calc
    _ ≤ ENNReal.ofReal K * (2 * ENNReal.ofReal (4 * ∑' d, mass d)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (vacuumShortSupportLine_row_le T mass hm₀ hm x))
    _ = ENNReal.ofReal (8 * K * ∑' d, mass d) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul hK]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL (by positivity))

/-- The physical native lattice row supplies both the summability and
the priced quotient line bound used in the all-allocation short sum.
The common mass and allowed spatial rate come from the moving family. -/
theorem physicalT3_uvShortWeightedLineCap_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ cap > 0,
    ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧
    ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
      (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀ = s →
      S2PhysicalChart F z O →
      (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (j : Fin 2) (T : RGTorusShape) (κ price : ℝ),
        κ * Real.sqrt s.val ≤ a → 0 ≤ price →
        let mass (x : HexCoord) := firstIntegrationSpatialWeight (κ * Real.sqrt s.val) x *
          ‖physicalVacuumNativeLatticeRow F z O j x‖
        Summable mass ∧ ∀ x,
          (∑' y, ENNReal.ofReal price * (2 * vacuumShortSupportLine T mass x y)) ≤
            ENNReal.ofReal (8 * price * M) := by
  obtain ⟨cap, hcap, hFamily⟩ := physicalVacuumNativeLatticeRows_weightedMass_of_supportBound B hB
  refine ⟨cap, hcap, fun C s hs => ?_⟩
  obtain ⟨a, M, ha, hM, hRows⟩ := hFamily C s hs
  refine ⟨a, M, ha, hM, ?_⟩
  intro w F z O K hChart hSupport hScale hO hFast j T κ price hκ hPrice mass
  obtain ⟨hSum, hBound⟩ := hRows w F z O K hChart hSupport hScale hO hFast j
  obtain ⟨hm, hMono⟩ := firstTreeExternalWeightedL1_mono
    (physicalVacuumNativeLatticeRow F z O j) a (κ * Real.sqrt s.val) hκ hSum
  exact ⟨hm, fun x => vacuumShortSupportLine_weightedPrice_row_le T mass
    (fun d => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hm hPrice (hMono.trans hBound) x⟩

end TiltedIsing.Impl.RG.Packet3
