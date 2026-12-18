-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource

import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledStopAlignment

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The absolute vacuum orders and the signed remainder bound control the
normalized source prefactor on its own frame. The same deleted determinant
appears in the raw formula and the two-sided determinant comparison. -/
theorem physicalT3_sourceStoppedPrefactorBound_of_zeroAmplitudeOrders_and_signedRemainder
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
    (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (selected : Fin 2 → Fin G.modes) (phase kinetic Δ : ℂ)
    (D : FourierTorus → ℂ) (E : Finset CoefficientRgEdge)
    {Cdet ρ : ℝ} (hCdet : 0 < Cdet) (hPhase : ‖phase‖ = 1)
    (hJet : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) :
    let A := movingNativeChart O
    let J := frame.J
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      D (mode 0) (mode 1)
    let field := ((T.scale : ℂ) ^ 2)⁻¹
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E 0
    let uv k := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource E) 0 k
    let shell j k := physicalT3NativeRegularVacuumOrder G A u UV j k
    let terminal k := physicalT3NativeTerminalVacuumOrder G A u J selected UV k
    let rem := (∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) +
      ((∑' k, uv k) + (∑ j ∈ Finset.range J, ∑' k, shell j k) + ∑' k, terminal k) +
      kinetic - (rgTorusVolume T : ℂ) * Δ
    let aug := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected UV)
    let size := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
    Summable (fun k => ‖uv k‖) →
    (∀ j < J, Summable (fun k => ‖shell j k‖)) →
    Summable (fun k => ‖terminal k‖) →
    ‖rem‖ ≤ ρ → Cdet⁻¹ * size ≤ ‖det‖ → ‖det‖ ≤ Cdet * size →
    aug ≠ 0 ∧ PhysicalT3NativePrefactorBound T D Δ
      ((phase * field * det * Complex.exp kinetic) * aug) (Cdet * Real.exp ρ) := by
  intro A J mode det field UV uv shell terminal rem aug size hUV hShell hTerminal hRem hLow hHigh
  obtain ⟨hAug, hFactor⟩ := physicalT3_sourceStoppedPrefactor_of_zeroAmplitudeOrders
    hT G frame O cut r u selected phase field det kinetic Δ E hJet hUV hShell hTerminal
  refine ⟨hAug, ?_⟩
  unfold PhysicalT3NativePrefactorBound
  rw [hmsosCanonicalSourceNormalization_eq_sampled T D (Δ' := Δ) rfl]
  exact (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet hLow hHigh
    ⟨phase, rem, hPhase, hRem, hFactor⟩).2

end TiltedIsing.Impl.RG.Packet3

end
