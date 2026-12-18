-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ProjectedOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSeedCharts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedShrunkInitial
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The shrunk UV price also bounds the error to the actual zero-image
chart on the selected member. Both winding and the omitted planar images
are paid from the same forcing allowance. -/
theorem s8Stopped_initialError_of_commonDisc_and_lengthMass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N₀ ≤ p.T.scale →
    ∀ (rUV : ℝ) (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord)
      {κ ρ σ τ C Bw B c θ rate M : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
      (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hC : 0 < C) (hBw : 0 ≤ Bw) (hB : 0 ≤ B)
      (hθ : 0 < θ) (hθ₁ : θ < 1) (hRate : 0 ≤ rate) (hRateWind : rate ≤ c)
      (hRateTail : rate ≤ min (τ * Real.sqrt (1 / (48 * S.H.val))) (σ / (96 * S.H.val))),
    let O := S.P.O p.i p.y
    let s := O.shell.dStar.val
    let R := 1 / (2 * ((E.card : ℝ) + 1) * C)
    s ≤ 1 →
    physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o E κ ρ s c C Bw hκ hρ O.shell.dStar.property →
    (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound
      (F.D.slice β) β p.ξ.val (S.P.cut p.i).cutoff.weights p.G p.frame O (Subtype.val ∘ e)
      κ ρ s σ τ hρ O.shell.dStar.property (B * C^(m+1))) →
    θ * (Bw * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (fun e : E => torusFirstStepModeCoordinates e.val.1)))) +
      (2 * θ) * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[p.T] (stoppedSourceSites p.T E))) * B ≤ M →
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ θ * R →
    let seeds := physicalT3_uvSmoothAlternatingRestartCharts (F.D.slice β) β p.ξ.val
      p.hT p.G p.frame O (S.P.cut p.i) rUV o X κ ρ hκ hρ
    ‖seeds.1 - p.stoppedZeroImageChart X κ ρ hκ hρ‖ ≤
      M * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * (s/2))) := by
  obtain ⟨N₀, hInitial⟩ :=
    physicalT3_uvRestart_sub_initial_le_of_zeroImageDecode_and_shrunkLengthMass S.H.val S.H.property E
  refine ⟨N₀, ?_⟩
  intro β Nseed p hN rUV o κ ρ σ τ C Bw B c θ rate M hκ hρ hσ hτ hC hBw hB hθ hθ₁
    hRate hRateWind hRateTail O s R hs₁ hWind hLength hPrice X hX seeds
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hPack : (E.card : ℝ) * R * C ≤ 1 / 2 := by
    have hDen : 0 < (2 * ((E.card : ℝ) + 1) * C) := by positivity
    dsimp only [R]
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hDen]
    nlinarith only [hC]
  have hError := hInitial (F.D.slice β) β p.ξ.val p.hT ((F.D.shapeConstant_bound β p.hβ).trans S.shape) hN p.G p.frame O
    (S.P.cut p.i) rUV o hκ hρ hs₁ hR hB hC.le hBw hC hσ hτ hθ hθ₁ hPack
    hRate hRateWind hRateTail hWind hLength hWind.2.1 X
    (by simpa only [R, min_self] using hX) (p.stoppedZeroImageChart X κ ρ hκ hρ) rfl
  exact hError.trans (mul_le_mul_of_nonneg_right hPrice (Real.exp_nonneg _))

end TiltedIsing.Impl.RG.Packet3
