-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.SelectedColumnPrefixTrimReserve

/-! # Ordinary receiving rows for the selected marked columns -/

public section

open Filter Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual ordinary receiving rows and their plane comparison are available
on the scalar comparison disc. The marked shell estimates may prescribe a
spatial cap and a lower bound on the degree weight before the disc is chosen. -/
theorem selectedNativeColumnOrdinaryPrefix_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      let D := packet7C3SelectedChart P
      let c i := packet7InitialRadius (D i)
      let base := nativePositionOrdinaryTrackSeedLabels
      ∃ d A B κ ρ : ℝ, 0 < d ∧ 0 < A ∧ 0 < B ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧
      20 * Real.sqrt G ≤ ρ ∧
      ∃ (u : ∀ _i : W.weights × DressedSourceParameter s.val b, ball (0 : ℂ) d → ℝ →
          NativePositionWords base.2)
        (v : ∀ _i : W.weights × DressedSourceParameter s.val b, ball (0 : ℂ) d →
          NativePositionWords base.2),
      (∀ i,
        (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) d →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j) ∧
      ∀ i (g : ball (0 : ℂ) d) (j : ℕ),
        let T (L : ℝ) := c i / 2 * L
        let U := nativePositionTorusTrack base (D i) g.val 0 (u i g)
        let Y := nativePositionPlaneTrack base (D i) g.val 1 0 (v i g)
        let labels := (nativePositionTrackLabels base j).2
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio (D i) g.val j‖ ≤ 1/201 ∧
        (∀ᶠ L in atTop,
          let X := nativePositionTorusTrackTarget (D i) g.val 1 0 j L 0
          (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters (D i))
            packet7C3UVProfile (c i) packet7Gaussian g.val L N) ≠ 0) ∧
          Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance (D i) g.val L j)
            (substitute X) n)‖) ∧
          ∀ k < j+1, nativeReceivingVacuum (D i) g.val L k ≠ 0) ∧
        (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim (c i) L) →ₗ[ℂ] ℂ),
          let mask := nativeReceivingLowModeProjection (c i) L j
          (∀ X, read (mask X) = read X) →
          HasSum (fun l => read (nativePositionTorusTrackRow base (D i) j L hT 0 (U j L) l))
            (read (mask (nativePositionTorusTrackTarget (D i) g.val 1 0 j L 0)))) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
          (labels.directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) ∧
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
          (labels.directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g.val‖) := by
  obtain ⟨S, hS, h⟩ := selectedNativeColumnOrdinaryPrefix_of_proposition10_and_trimReserve support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs G cap hcap
  obtain ⟨d, A, B, κ, ρ, hd, hA, hB, hκ, hcap', hρ, hGram, _, u, v, hCarry, hPrefix⟩ :=
    h P hs G cap hcap
  exact ⟨d, A, B, κ, ρ, hd, hA, hB, hκ, hcap', hρ, hGram, u, v, hCarry, hPrefix⟩

end TiltedIsing.Impl.Reference.Packet7R1
