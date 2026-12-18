-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedShells
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeHistoryBounds

/-! # Curvature controls on the route B native half chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- On the unresized selected half chart, price the nonlinear covariance
at its causal incoming prefix and the linear covariance at every ratio
in the same disc. The curvature row is normalized before taking its
line and Gram bounds. -/
theorem routeB_curvatureShells_on_compactNativeCharts
    (support : ℝ) (hsupport : 0 < support) :
    ∃ a S κ c₁ cΓ γ : ℝ, 0 < a ∧ 0 < S ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          (∀ j z, ‖z‖ ≤ a →
            SourceRGShellBounds D j κ c₁ cΓ (criticalComplexShells D (fun _ => z) true j)) ∧
          ∀ (z : ℕ → ℂ), (∀ k, ‖z k‖ ≤ a) → ∀ j,
            let μ := ‖(infraredScale D.shell j : ℂ) /
              criticalComplexCumulativeNormalization z (j - 1)‖
            SourceRGShellBounds D j κ c₁ γ (fun w q => (μ : ℂ)⁻¹ *
              (criticalComplexShells D z false j w q -
                criticalComplexShells D (fun _ => z j) true j w q)) ∧
            0 < μ ∧ μ ≤ D.shell.dStar.val * (2 / 3 : ℝ) ^ j := by
  obtain ⟨a, S, κ, c₁, cΓ, γ, _, _, ha, hS, hκ, hc₁, hcΓ, hγ, _, _, h⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
  refine ⟨a, S, κ, c₁, cΓ, γ, ha, hS, hκ, hc₁, hcΓ, hγ, ?_⟩
  intro W s b P hs i y D
  have hD := (h W s b P hs i y D.shell.dStar le_rfl).2
  have hResize : criticalResizeCutoff (physicalNativeShellChart (movingNativeChart (P.O i y)))
      D.shell.dStar le_rfl = D := criticalResizeCutoff_self D
  rw [hResize] at hD
  refine ⟨fun j z hz => ?_, fun z hz j => ?_⟩
  · exact (hD (fun _ => z) (fun _ => hz) j).2.1
  · have hs := (hD z hz j).2.2
    have hRef (w : Fin 2) (q : ℝ × ℝ) :
        criticalComplexShells D z true j w q =
          criticalComplexShells D (fun _ => z j) true j w q := by
      simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
    simpa only [hRef] using hs

end TiltedIsing.Impl.RG.Packet3
