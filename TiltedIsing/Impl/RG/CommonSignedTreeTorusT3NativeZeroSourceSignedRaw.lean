-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRaw
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceStopAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticDeletion
import Mathlib.Tactic

/-! # The exact signed raw factor on the native zero-source stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

noncomputable section

/-- The signed zero-source identity on the matched native grid before
division by the terminal augmentation. It keeps the Fourier Jacobian,
the deleted determinant, and the two field factors in their complex
units. Neither selected eigenvalue enters a denominator. -/
theorem physicalT3_rgBerezin_zero_eq_signedNativeStop_of_geometry
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    {V : JetKernel (movingNativeChart O).shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3ReferenceHistory (movingNativeChart O) V u)
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member))
    (hD : O.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k = 1) :
    let A := movingNativeChart O
    let P := sourceFastSetup S.family S.member
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgDressedFourierDispersion P) (mode 0) (mode 1)
    ΔD ≠ 0 →
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    let z k := KernelChart.z (u k).1
    let Z := criticalComplexCumulativeNormalization z
    let q := physicalT3NativeMomentum G A
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
    let χ j i := nativeAdaptedInfraredCutoff A j (q i)
    (∀ j ≤ J, ‖z j‖ ≤ 1 / 4) →
    (∀ j ≤ J, ∀ i, i ∉ Finset.univ.image selected → χ j i ≠ 0 →
      L i + R i / Z (j-1) ≠ 0 ∧ (1 + z j * (χ j i : ℂ)) * L i + R i / Z (j-1) ≠ 0) →
    (∀ j < J, ∀ i, i ∉ Finset.univ.image selected → χ (j+1) i ≠ 0 →
      L i ≠ 0 ∧ ‖R i / (Z j * L i)‖ ≤ 1 / 2) →
    let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
    let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
      physicalT3NativeSelectedKineticResidual G A z Z J selected
    rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1 (fun _ => 0) =
      (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ *
        (ZJ^2)⁻¹ * (ZJ / (T.scale : ℂ))^2 * ΔD * Complex.exp kinetic *
          berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  classical
  intro A P mode ΔD hΔ UV z Z q L R χ hz hden hsmall ZJ kinetic
  have hRaw := physicalT3_rgBerezin_zero_eq_nativeSlowReadout_of_geometry F β hβ ξ hξ hT
    G hy S O cut r hr hGeo hp hχ hD hbare hplateau hΔ
  have hStop := physicalT3_nativeSlowBerezin_eq_stopped_of_geometry G h hGeo UV hz hden hsmall
  have hζ (j : ℕ) (hj : j < J) : 1 + z (j+1) ≠ 0 :=
    norm_pos_iff.mp (by linarith [norm_one_add_ge (x := z (j+1)), hz (j+1) hj])
  have hDelete := physicalT3_nativeKineticDeletion_of_geometry hGeo z Z hζ
  have hZJ : ZJ = Z J := h.scalar_normalization J J le_rfl
  rw [hRaw, hStop, hDelete, hZJ]
  ring

end

end TiltedIsing.Impl.RG.Packet3
