-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceAugmentation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceWitness

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Identify the normalized transfer factor from the three actual
zero-amplitude vacuum sums, on the very frame used for the source. -/
theorem physicalT3_sourceStoppedPrefactor_of_zeroAmplitudeOrders
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
    (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (selected : Fin 2 → Fin G.modes) (phase field det kinetic Δ : ℂ)
    (E : Finset CoefficientRgEdge) (hJet : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) :
    let A := movingNativeChart O
    let J := frame.J
    let jet := physicalTorusUVJetFactor G frame O 0
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E 0
    let uv k := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource E) 0 k
    let shell j k := physicalT3NativeRegularVacuumOrder G A u UV j k
    let terminal k := physicalT3NativeTerminalVacuumOrder G A u J selected UV k
    let ell := (∑' k, uv k) + (∑ j ∈ Finset.range J, ∑' k, shell j k) + ∑' k, terminal k
    let volume : ℂ := rgTorusVolume T
    let rem := (∑ i, Complex.log (jet i)) + ell + kinetic - volume * Δ
    let aug := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected UV)
    Summable (fun k => ‖uv k‖) →
    (∀ j < J, Summable (fun k => ‖shell j k‖)) →
    Summable (fun k => ‖terminal k‖) →
    aug ≠ 0 ∧ (phase * field * det * Complex.exp kinetic) * aug =
      phase * Complex.exp (volume * Δ) * field * det * Complex.exp rem := by
  intro A J jet UV uv shell terminal ell volume rem aug hUV hReg hTerm
  have hAug := (physicalT3_sourceStoppedAugmentation_of_orders
    hT G frame O cut r u J selected E 0 hJet hUV hReg hTerm).2
  change aug = (∏ i, jet i) * Complex.exp ell at hAug
  refine ⟨?_, physicalT3_sourcePrefactor_eq_of_signedVacuum jet hJet rfl hAug⟩
  rw [hAug]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hJet i) (Complex.exp_ne_zero _)

end TiltedIsing.Impl.RG.Packet3

end
