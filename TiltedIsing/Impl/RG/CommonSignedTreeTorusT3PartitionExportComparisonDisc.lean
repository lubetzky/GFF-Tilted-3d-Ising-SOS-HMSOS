-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedStop
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportTerminalPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ReceivingDisc
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectorPoint

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

local instance comparisonDiscFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Join the scalar Taylor estimates and terminal estimates on a disc chosen
before the receiving frame, keeping the raw vacuum estimate at that frame. -/
theorem s8Stopped_comparisonDisc_of_scalarRows_and_terminalChart
    (E : Finset CoefficientRgEdge) (response : CoefficientRgFiniteSourceFunctional E)
    {rUV rReg rChart rResponse KUV KReg c : ℝ}
    (hUV : 0 < rUV) (hReg : 0 < rReg) (hChart : 0 < rChart) (_hc : 0 ≤ c)
    (hResponse : 0 < rResponse) (hKUV : 0 < KUV) (hKReg : 0 < KReg)
    (hRadius : rResponse ≤ response.smallerRadius) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
      (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
      (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
      (cut : TorusFirstStepCutoff) (radius : ℝ)
      (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
      (selected : Fin 2 → Fin G.modes) (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
      (D : FourierTorus → ℂ) (Δ : ℂ) {lo κ ρ M Berr Cdet η : ℝ},
    let A := movingNativeChart O
    let J := frame.J
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut radius G.sites E
    let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let wind := (T.scale : ℝ) * A.shell.dStar.val
    let fUV X := Complex.log (a 0 X / a 0 0) - response.ultraviolet X
    let fReg j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X) -
      response.scaleTerm j X
    S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ rChart M Berr c →
    (S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ rChart M Berr c →
      S8StoppedRawVacuumAt (β := β) (ξ := ξ) hT G frame O cut radius u selected E D Δ Cdet η) →
    Nonempty (HmsosSampledScalarTaylorRows E rUV KUV (Real.exp (-c * Real.sqrt wind)) fUV) →
    (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E rReg KReg (dyadicSourceTerm (1 / 2) c wind j) (fReg j))) →
    (∀ X, ‖X‖ ≤ rChart → GrassmannEven (UV X) ∧ ∀ j ≤ J, a j X ≠ 0) →
    (∀ X, ‖X‖ ≤ rResponse → ‖response.ultraviolet X‖ ≤ 2) →
    S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ r M Berr c ∧
    S8StoppedRawVacuumAt (β := β) (ξ := ξ) hT G frame O cut radius u selected E D Δ Cdet η ∧
    Nonempty (HmsosSampledScalarTaylorRows E r K (Real.exp (-c * Real.sqrt wind)) fUV) ∧
    (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E r K (dyadicSourceTerm (1 / 2) c wind j) (fReg j))) ∧
    ∀ X, ‖X‖ ≤ r → ‖X‖ ≤ response.smallerRadius ∧ GrassmannEven (UV X) ∧
      (∀ j ≤ J, a j X ≠ 0) ∧ ‖response.ultraviolet X‖ ≤ 2 := by
  obtain ⟨r, K, hr, hK, hPacking, hrBoth, hJoin⟩ :=
    s8Stopped_commonDisc_of_chartAndTaylorRadii E hUV hReg hChart
      (lt_min hChart hResponse) hKUV hKReg
  have hrChart := hrBoth.trans (min_le_left rChart rResponse)
  have hrResponse := hrBoth.trans (min_le_right rChart rResponse)
  refine ⟨r, K, hr, hK, hPacking, ?_⟩
  intro F β ξ T hT G frame O cut radius u selected Q D Δ lo κ ρ M Berr Cdet η
    A J UV a wind fUV fReg hTerminal hVac hU hR hAug hBound
  have hWeight (j : ℕ) : 0 ≤ dyadicSourceTerm (1 / 2) c wind j := by
    unfold dyadicSourceTerm dyadicWeight
    positivity
  obtain ⟨hTerm, hUVRows, hRegular⟩ :=
    hJoin G A u UV J selected Q hTerminal (Real.exp_pos _).le (fun j _ => hWeight j) hU hR
  refine ⟨hTerm, hVac hTerminal, hUVRows, hRegular, ?_⟩
  intro X hX
  obtain ⟨hEven, hNonzero⟩ := hAug X (hX.trans hrChart)
  exact ⟨(hX.trans hrResponse).trans hRadius, hEven, hNonzero, hBound X (hX.trans hrResponse)⟩

end TiltedIsing.Impl.RG.Packet3

end
