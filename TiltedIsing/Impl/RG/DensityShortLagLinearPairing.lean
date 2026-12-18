-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.DensityCausalCurvaturePrice

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Packet3 TiltedIsing.Impl.Reference Packet7R1

variable {F : Family} {β x y d : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights}

/-- The curvature comparison's intermediate run uses the linear covariance
at the physical incoming ratios and retains the physical ordinary endpoint
and local history. -/
noncomputable def packet8NativeRunYLinearPairing (T : Packet8NativeTrajectoryAt hb hx w d) :
    Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false) :=
  let Y := packet8NativeRunYPhysical T
  let z (j : ℕ) := (T.normalization.z j : ℂ)
  let oldPair (j : ℕ) := rescalePairing
    (sourceRGShellPairing T.native (criticalComplexShells T.native z true j))
    (1 + (Y.history j).2)⁻¹
  { Y with oldPair := oldPair }

/-- The primitive's preparation restores the linear multiplier in the
physical receiving units. -/
theorem packet8NativeRunYLinearPairing_prepared (T : Packet8NativeTrajectoryAt hb hx w d)
    (hT : T.IsMatched) (j : ℕ) :
    (packet8NativeRunYLinearPairing T).toPrimitive.paired j =
      sourceRGShellPairing T.native
        (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j) := by
  let Y := packet8NativeRunYPhysical T
  let G := sourceRGShellPairing T.native
    (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)
  let u := 1 + (Y.history j).2
  have hu : u ≠ 0 := packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT j
  change rescalePairing (rescalePairing G u⁻¹) u = G
  simpa only [inv_inv] using item4_rescalePairing_cancel G u⁻¹ (inv_ne_zero hu)

/-- The retained physical ratios give the curvature pairing price
between the physical run and its linear replacement at the same history. -/
theorem packet8NativeRunY_relativePairing_of_curvatureBounds
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ)
    {κ C Γ γ M : ℝ} (hC : 0 < C) (hΓ : 0 < Γ) :
    let z := T.normalization.z
    let G (b : Bool) := criticalCausalShells (criticalHalfCutoff T.native)
      (criticalMatchingShell (criticalHalfCutoff T.native) (adaptedInfraredCutoff T.native 0) b)
      z (criticalCumulativeNormalization z) b j
    let μ := infraredScale T.native.shell j / criticalCumulativeNormalization z (j - 1)
    SourceRGShellBounds T.native j κ C Γ (G true) →
    SourceRGShellBounds T.native j κ C γ
      (fun w q => (μ : ℂ)⁻¹ * (G false w q - G true w q)) →
    (0 ≤ 2 * (max 1 (γ / Γ) * μ) ∧
      (packet8NativeRunYLinearPairing T).RelativePairing (packet8NativeRunYPhysical T)
        j κ C Γ M (2 * (max 1 (γ / Γ) * μ))) ∧
      2 * (max 1 (γ / Γ) * μ) ≤ (2 * max 1 (γ / Γ) * T.native.shell.dStar.val) * decay (1 / 8)^j := by
  intro z G μ hShell hCurv
  obtain ⟨_, _, hRatios⟩ := hT.ratios
  have hz (t : ℕ) (_ht : t ≤ j) : |z t| ≤ 1 / 4 := by
    have ht := (hRatios t).2.2.1
    rw [(hRatios t).1, Complex.norm_real] at ht
    exact ht.le.trans (by norm_num)
  have hRatio : ((packet8NativeRunYPhysical T).history j).2 = (z j : ℂ) :=
    T.nativeState_ratio_eq hT j
  have hLinear : (packet8NativeRunYLinearPairing T).toPrimitive.paired j =
      sourceRGShellPairing T.native (G true) := by
    rw [packet8NativeRunYLinearPairing_prepared T hT j,
      criticalComplexShells_ofReal T.native z T.normalization.z_zero true j]
  have hPhysical : (packet8NativeRunYPhysical T).toPrimitive.paired j =
      sourceRGShellPairing T.native (G false) := (p8YPhysical_state_of_isMatched T hT j).2
  exact packet8Density_relativePairing_of_causalCurvature T.native _ rfl rfl rfl
    (packet8NativeRunYLinearPairing T) (packet8NativeRunYPhysical T) z j
    hC hΓ hz rfl hRatio hLinear hPhysical hShell hCurv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
