-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8SampledOrdinary
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedSeedCap
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ColdSeedOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The stopped preflight already retains the wide compensation control.
It supplies a linear cold bound at twice the sampled spatial and degree
weights on the same trajectory, including the selected local counterterm. -/
theorem s8Stopped_compensatedSeed_of_stoppedPreflight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    {S : S8Selection F W} {lo : ℝ} {hlo : 0 < lo}
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (C : JetFlowConstants) (hκ : C.κ ≤ S.κ.val) (hρ : 2 * C.ρ ≤ S.ρ)
    (hs : S.s.val ≤ 1) :
    ∃ B > 0, ∀ᶠ β : ℝ in atTop,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
    let d := coefficientRgMovingScale S.Cd S.cd β
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
      (c : SourceCriticalCoordinates),
    ‖p.y.val‖ ≤ S.Y * d →
    let T := p.toNativeTrajectory hm c
    let s := infraredScale T.native.shell 0
    T.compensated.normAt (2 * S.κ.val) S.ρ s ≤ ENNReal.ofReal (B * d) ∧
      T.compensated.normAt (2 * C.κ) (2 * C.ρ) s ≤ ENNReal.ofReal (B * d) := by
  obtain ⟨η, Ci, Cg, hη, hCi, hCg, hSpace, hDegree, hGram, hCorrection⟩ := hCap.compensated
  let A := 16 * (1 + 4 / η^2 + 24 / η^4) * (S.s.val^2)⁻¹ + (6 * S.ρ^2 + S.ρ^4) * S.Y
  let K := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt Cg / S.ρ)^2
  have hA : 0 < A := by
    dsimp only [A]
    have hTerm : 0 < 16 * (1 + 4 / η^2 + 24 / η^4) * (S.s.val^2)⁻¹ := by
      positivity [S.s.property]
    exact add_pos_of_pos_of_nonneg hTerm (by positivity [S.yNonneg])
  have hK : 0 < K := add_pos_of_pos_of_nonneg (by norm_num)
    (by positivity [jetKernelOneStepSelfConstant_nonneg])
  have hρS : 0 < S.ρ := (by norm_num : (0 : ℝ) < 2).trans_le S.rho
  refine ⟨K * A, mul_pos hK hA, ?_⟩
  filter_upwards [(firstBulkRate_tendsto_zero S.Cd S.cd S.cd.property).eventually_le_const
    (div_pos (by norm_num : (0 : ℝ) < 1) (mul_pos (div_pos hCi hCg) hA))] with β hβ
  intro Nseed p d hm c hy T s
  have hd : 0 ≤ d := (mul_pos S.Cd.property (Real.exp_pos _)).le
  have hSmall : (Ci / Cg) * (A * d) ≤ 1 := by
    change d ≤ 1 / (Ci / Cg * A) at hβ
    exact (mul_assoc (Ci / Cg) A d ▸ (le_div_iff₀' (mul_pos (div_pos hCi hCg) hA)).mp hβ)
  obtain ⟨G⟩ := hCorrection p.i p.y
  have hSeed := T.compensated_normAt_le_of_markedZero_of_outerControl
    ⟨2 * S.κ.val, by positivity [S.κ.property]⟩ hη hρS hDegree hd S.yNonneg hs
    (by
      change 2 * (2 * S.κ.val) * Real.sqrt S.s.val + η ≤ S.A.val
      rw [show 2 * (2 * S.κ.val) = 4 * S.κ.val by ring]
      exact hSpace)
    hy G hGram hSmall
  have hWide : T.compensated.normAt (2 * S.κ.val) S.ρ s ≤ ENNReal.ofReal (K * A * d) := by
    have hScale : T.scale.val = S.s.val := rfl
    rw [hScale] at hSeed
    simpa only [K, A, mul_assoc] using hSeed
  have hs₀ : 0 ≤ s := div_nonneg T.native.shell.dStar.property.le (by positivity)
  have hρ₀ : 0 ≤ 2 * C.ρ := mul_nonneg (by norm_num) (zero_le_one.trans C.rho_ge_one)
  exact ⟨hWide, ((T.compensated.normAt_le_of_spatialWeight_le hs₀
    (mul_le_mul_of_nonneg_left hκ (by norm_num))).trans
    (T.compensated.normAt_le_of_degreeWeight_le hs₀ hρ₀ hρ)).trans hWide⟩

end TiltedIsing.Impl.RG.Packet3

end
