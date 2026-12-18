-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedJointZeroSource
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51

/-- Use the selected S-8 normalization on the density-tuned endpoint.
The size floor precedes the slope and target density, and the vacuum and
history are those of the tuned marked kernel. -/
theorem physicalPacketFive_tunedNativeProvider_of_selectedComparison
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (Q : Set OpenDensitySimplex) (sites : ℕ ≃ HexCoord) (B : ℝ)
    (w : Q × DressedSourceParameter S.s.val S.b → W.weights)
    {lo I c₁ cΓ Buv rate C : ℝ}
    (hBuv : 0 ≤ Buv) (hRate : 0 < rate) (hC : 0 ≤ C)
    (hNative : S8SelectedNativeComparison S lo I c₁ cΓ)
    (hWindows : ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hb ξ i y sites,
            S8NativeWindowsAt hb ξ i y sites hw Nwin Buv rate)
    (hTuned : ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (sites : ℕ ≃ HexCoord) (density : Q),
        ∃ (y : DressedSourceParameter S.s.val S.b)
          (hw : S8MarkedAt hb ξ (w (density, y)) y sites),
          let i := w (density, y)
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
          S8NativeMatchedAt hb ξ i y sites hw C criticalHistoryExponent ∧
          PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (S.P.fast i) y)
            (B * coefficientRgMovingScale S.Cd S.cd β)) :
    ∃ Cdet A U g Cr Cu Cq K L : ℝ,
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g / 2) (g ^ 2 / 8) ∧ 0 ≤ L ∧
      ∀ᶠ β : ℝ in atTop, ∃ N₀ : ℕ,
        ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (density : Q),
          ∃ (i : W.weights)
            (z : DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) (Δ : ℂ)
            (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (S.P.O i z)) false) j),
            PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (S.P.fast i) z)
              (B * coefficientRgMovingScale S.Cd S.cd β) ∧
            PhysicalT3NativeZeroSourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
              S.P i z Δ u S.H.val lo (2 * lo) 1 Cdet A U g S.Cd S.cd Cr Cu Cq K L N₀ := by
  classical
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, hSmall, _, _, _, _, hL, hCompare⟩ :=
    hNative Buv rate C criticalHistoryExponent hBuv hRate hC (by norm_num [criticalHistoryExponent])
  refine ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, hSmall, hL, ?_⟩
  filter_upwards [hCompare, hWindows, hTuned] with β hCompare hWindows hTuned
  by_cases hb : β ∈ (F.D.slice β).betaRange
  · obtain ⟨Nwin, hWindows⟩ := hWindows hb
    obtain ⟨N₀, _, hCompare⟩ := hCompare hb Nwin
    refine ⟨N₀, ?_⟩
    intro hb ξ density
    obtain ⟨y, hw, hy, hMatch, hDispersion⟩ := hTuned hb ξ sites density
    let i := w (density, y)
    obtain ⟨hw', hNativeAt⟩ := hCompare ξ i y sites hy
    have hZero := (hNativeAt hMatch (hWindows ξ i y hy hw)).1
    exact ⟨i, y, _, _, hDispersion, hZero⟩
  · exact ⟨0, fun hb' => (hb hb').elim⟩

end TiltedIsing.Impl.RG.Packet3
