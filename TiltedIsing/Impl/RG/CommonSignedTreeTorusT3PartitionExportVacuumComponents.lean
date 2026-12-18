-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedStop
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportTerminalVacuum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

/-- Add the UV, regular and kinetic discrepancies and the absolute terminal
mass on the same chart and stopped polynomial. -/
theorem s8Stopped_rawVacuum_of_scalarComparisons_and_terminalChart
    {H lo I : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < I) :
    ∃ Cchart ηterm Cterm : ℝ, 0 ≤ Cchart ∧ 0 < ηterm ∧ 0 ≤ Cterm ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
    (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (rUV : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (selected : Fin 2 → Fin G.modes) (E : Finset CoefficientRgEdge)
    (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (D : FourierTorus → ℂ) (Δ Δuv Δreg Δkin : ℂ) (Cdet η : ℝ)
    {κ ρ r M Berr c bu br bk : ℝ},
    let A := movingNativeChart O
    let J := frame.J
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut rUV G.sites E
    let uOrder k := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut rUV G.sites
      (0 : CoefficientRgFiniteSource E) 0 k
    let reg j k := physicalT3NativeRegularVacuumOrder G A u (UV 0) j k
    let z j := KernelChart.z (u j).1
    let Z := criticalComplexCumulativeNormalization z
    let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
      physicalT3NativeSelectedKineticResidual G A z Z J selected
    let V : ℂ := rgTorusVolume T
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      D (mode 0) (mode 1)
    let size := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
    0 ≤ κ → 2 ≤ ρ → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    ‖z J‖ ≤ 1 / 4 →
    S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ r M Berr c →
    Cchart * ‖Q‖ ≤ ηterm →
    (∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) →
    Summable (fun k => ‖uOrder k‖) → (∀ j < J, Summable (fun k => ‖reg j k‖)) →
    Δ = Δuv + Δreg + Δkin →
    ‖((∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) + ∑' k, uOrder k) -
      V * Δuv‖ ≤ bu →
    ‖(∑ j ∈ Finset.range J, ∑' k, reg j k) - V * Δreg‖ ≤ br →
    ‖kinetic - V * Δkin‖ ≤ bk → bu + br + bk + Cterm * ‖Q‖ ≤ η →
    Cdet⁻¹ * size ≤ ‖det‖ → ‖det‖ ≤ Cdet * size →
    S8StoppedRawVacuumAt (β := β) (ξ := ξ) hT G frame O cut rUV u selected E D Δ Cdet η := by
  obtain ⟨Cchart, ηterm, Cterm, hCchart, hηterm, hCterm, hVacuum⟩ :=
    s8Stopped_terminalVacuumMass_of_balancedTerminalChart hH hlo hI
  refine ⟨Cchart, ηterm, Cterm, hCchart, hηterm, hCterm, ?_⟩
  intro F β ξ T hT G frame O cut rUV u selected E Q D Δ Δuv Δreg Δkin Cdet η
    κ ρ r M Berr c bu br bk A J UV uOrder reg z Z kinetic V mode det size
    hκ hρ hShape hInv hz hChart hSmall hFac hUV hReg hDelta hU hR hK hBudget hLow hHigh
  obtain ⟨hTerm, hTermMass⟩ := hVacuum G A u UV J selected Q hκ hρ hShape hInv hz hChart hSmall
  refine ⟨hFac, hUV, hReg, hTerm, ?_, hLow, hHigh⟩
  let x := ((∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) + ∑' k, uOrder k) -
    V * Δuv
  let y := (∑ j ∈ Finset.range J, ∑' k, reg j k) - V * Δreg
  let w := kinetic - V * Δkin
  let t := ∑' k, physicalT3NativeTerminalVacuumOrder G A u J selected (UV 0) k
  change ‖(∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) +
    ((∑' k, uOrder k) + (∑ j ∈ Finset.range J, ∑' k, reg j k) + t) +
    kinetic - V * Δ‖ ≤ η
  have hSplit : (∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) +
      ((∑' k, uOrder k) + (∑ j ∈ Finset.range J, ∑' k, reg j k) + t) +
      kinetic - V * Δ = x + y + w + t := by
    dsimp only [x, y, w]
    rw [hDelta]
    ring
  rw [hSplit]
  calc
    _ ≤ ‖x + y + w‖ + ‖t‖ := norm_add_le _ _
    _ ≤ (‖x + y‖ + ‖w‖) + ‖t‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖x‖ + ‖y‖ + ‖w‖) + ‖t‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ bu + br + bk + Cterm * ‖Q‖ :=
      add_le_add (add_le_add (add_le_add hU hR) hK) (norm_tsum_le_tsum_norm hTerm |>.trans hTermMass)
    _ ≤ η := hBudget

end TiltedIsing.Impl.RG.Packet3

end
