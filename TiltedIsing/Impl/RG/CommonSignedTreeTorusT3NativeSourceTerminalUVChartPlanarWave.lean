-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothOutgoing

import all TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase

/-! # Smooth receiving on the original lifted planar sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The shell-zero plane wave keeps the lifted position and the original
colour normalization. The outer smooth cutoff multiplies its absorbed
reciprocal on the shifted grid. -/
@[expose] noncomputable def physicalFieldBarePlanarSmoothWave
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (p : HexVertex) : GeneratorSpace G.modes :=
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge G.twist
  let x := torusFirstStepModeCoordinates p.1
  let scale i :=
    (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i) : ℂ) *
      (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let wave (i : Fin G.modes) (z : HexCoord) := Complex.exp
    (Complex.I * (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
      (z.1, z.2) : ℂ))
  (torusFirstStepGeneratorColorEquiv G.modes).symm
    (fun i => if p.2 then 0 else scale i * (-(f⁻¹ * g) * wave i x),
      fun i => if p.2 then scale i * (-(f * N⁻¹ * g⁻¹) * wave i (-x)) else 0)

/-- The native active test sees the same gauge-free lifted wave with
either the original mode masks or the smooth receiving multiplier. -/
theorem physicalFieldBarePlanarSmoothWave_eq_on_active
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (p : HexVertex) {S₀ : Finset (Fin G.modes)}
    (hSupport : ∀ i ∈ S₀, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) i) ≠ 0) :
    finiteVolumeActiveModeProjection S₀ (physicalFieldBarePlanarSmoothWave G S O p) =
      finiteVolumeActiveModeProjection S₀ (physicalFieldBarePlanarRetainedWave G S O 0 p) := by
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let P := finiteVolumeActiveModeProjection S₀
  let v := physicalFieldBarePlanarSmoothWave G S O p
  let w := physicalFieldBarePlanarRetainedWave G S O 0 p
  have hc (i : Fin G.modes) (hi : i ∈ S₀) :
      (C v).1 i = (C w).1 i ∧ (C v).2 i = (C w).2 i := by
    have hNative := hSupport i hi
    have hOuter := movingNativeChart_outer_plateau O 0 _ hNative
    have hO : i ∈ coefficientRgRetainedCutoffModes O 0
        (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid) := by
      simp only [coefficientRgRetainedCutoffModes, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply]
      change adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i) ≠ 0
      rw [hOuter]
      exact one_ne_zero
    have hA : i ∈ coefficientRgRetainedCutoffModes (physicalNativeShellChart (movingNativeChart O)) 0
        (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
          (G.flavorTwist (physicalNativeShellChart (movingNativeChart O))) ∘ G.grid) := by
      simp only [coefficientRgRetainedCutoffModes, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply]
      change nativeAdaptedInfraredCutoff (movingNativeChart O) 0
        (physicalT3NativeMomentum G (movingNativeChart O) i) ≠ 0
      exact hNative
    simp only [v, w, physicalFieldBarePlanarSmoothWave, physicalFieldBarePlanarRetainedWave,
      LinearEquiv.apply_symm_apply, C, hOuter, Complex.ofReal_one, one_mul, hO, hA,
      and_self, ite_true]
  have hExpand (u : GeneratorSpace G.modes) :
      u = (∑ i, (C u).1 i • blackVector i) + ∑ i, (C u).2 i • whiteVector i := by
    apply C.injective
    simp only [map_add, map_sum, map_smul, C, lastMode_colorCoordinates_black,
      lastMode_colorCoordinates_white]
    apply Prod.ext <;> funext i <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  change P v = P w
  rw [hExpand v, hExpand w]
  simp only [map_add, map_sum, map_smul, P, finiteVolumeActiveModeProjection_black,
    finiteVolumeActiveModeProjection_white]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ S₀ <;> simp [hi, (fun h => (hc i h).1)]
  · exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ S₀ <;> simp [hi, (fun h => (hc i h).2)]

end TiltedIsing.Impl.RG.Packet3
