-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportZeroAmplitude
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceAugmentation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceWitness

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach
/-- Use the native comparison's own nearest-mode stop at the supplied twist.
The deleted determinant and the ordinary stop both use this enumeration. -/
theorem s8Stopped_frame_of_nativeComparison
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {β : ℝ} (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord)
    (hw : S8MarkedAt hβ ξ i y sites)
    {lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ} {N₀ : ℕ}
    (hComp : S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀)
    {T : RGTorusShape} (hT : T ∈ (F.D.slice β).tori) (hShape : rgTorusShapeNorm T ≤ S.H.val)
    (hN : N₀ ≤ T.scale) (twist : Fin 3 → ℂ) (hTwist : IsUnitTwist twist) :
    let O := S.P.O i y
    let chart := movingNativeChart O
    let u := PhysicalT2BulkHistory.state chart (s8NativeKernel hβ ξ i y sites hw)
    let D := rgDressedFourierDispersion (sourceFastSetup (S.P.fast i) y)
    ∃ (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
      (hf : frame.family = S.P.fast i) (selected : Fin 2 → Fin G.modes) (r : ℝ),
      G.twist = twist ∧ (hf ▸ frame.member :
        DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y ∧ r ≠ 0 ∧
      let mode w := rgFourierProjection (chart.shell.p w + physicalT3NativeMomentum G chart (selected w))
      let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
        D (mode 0) (mode 1)
      let size := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
      PhysicalT3TerminalGeometry G chart u selected frame.J lo (2 * lo) ∧
      Cdet⁻¹ * size ≤ ‖det‖ ∧ ‖det‖ ≤ Cdet * size ∧
      ∀ E : Finset CoefficientRgEdge,
      let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β ξ.val hT G frame O
        (S.P.cut i) r G.sites E 0
      let stopped := physicalT3NativeStoppedPolynomial G chart u frame.J selected UV
      grassmannScalarPart 2 stopped ≠ 0 ∧
      ‖physicalT3SourceStoppedAction stopped‖ ≤
        max ‖pair (n := 2) 0 0‖ (max ‖pair (n := 2) 1 1‖
          ‖pair (n := 2) 0 0 * pair 1 1‖) * (2 * A + U) := by
  classical
  intro O chart u D
  obtain ⟨G, hG⟩ := physicalT3_exists_grid_of_twist T twist
  have hu : IsUnitTwist G.twist := hG.symm ▸ hTwist
  obtain ⟨_, _, hReadout⟩ := hComp.1 T hT hShape hN
  obtain ⟨frame, hf, sel, r, phase, rem, hMember, hr, hGeo, _, _, hAug, _, _, _, _, _, data,
    _, _, _, _, _, hExp, hDet, _, _, ⟨up, um, v, hAction, hBare₀, hBare₁, hSmall, _⟩, _⟩ :=
    hReadout G hu
  refine ⟨G, frame, hf, sel, r, hG, hMember, hr, hGeo, hDet.1, hDet.2, ?_⟩
  intro E UV stopped
  have hUV := physicalTorusCompensatedUVPolynomial_zero_eq_empty
    (F.D.slice β) β ξ.val hT G frame O (S.P.cut i) r E
  dsimp only [stopped, UV]
  rw [hUV]
  refine ⟨hAug, ?_⟩
  rw [hAction] at hExp
  exact physicalT3_sourceStoppedAction_bound_of_emptySourceReadout hBare₀ hBare₁ hSmall hExp

end TiltedIsing.Impl.RG.Packet3

end
