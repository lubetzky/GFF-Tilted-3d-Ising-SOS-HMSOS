-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonVacuumGuards

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonCallback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportCommonDisc

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

local instance comparisonCommonDiscCallbackFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The frame callback keeps the comparison's grid, stop and ordinary
connected action. Its radius and Taylor constant use only the common
scalar and chart data. -/
theorem s8Stopped_comparisonCallback_of_commonDiscRows
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β) (hw : p.Marked)
    (E : Finset CoefficientRgEdge) (rUV : ℝ) (selected : Fin 2 → Fin p.G.modes)
    (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T))
    (response : CoefficientRgFiniteSourceFunctional E)
    (Δ : ℂ) {lo κ ρ M Berr Cdet η Cchart ε Dterm C₀ c : ℝ}
    {rUVRows rReg rChart rResponse KUV KReg : ℝ}
    (hUV : 0 < rUVRows) (hReg : 0 < rReg) (hChart : 0 < rChart)
    (hResponse : 0 < rResponse) (_hc : 0 ≤ c) (hKUV : 0 < KUV) (hKReg : 0 < KReg)
    (hRadius : rResponse ≤ response.smallerRadius) :
    let join := s8Stopped_commonDisc_of_chartAndTaylorRadii E
      hUV hReg hChart (lt_min hChart hResponse) hKUV hKReg
    let R := join.choose
    let K := join.choose_spec.choose
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let u := PhysicalT2BulkHistory.state A (p.kernel hw)
    let J := p.frame.J
    let D := rgDressedFourierDispersion (sourceFastSetup (S.P.fast p.i) p.y)
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV p.G.sites E
    let a j X := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) j)
    let wind := (p.T.scale : ℝ) * A.shell.dStar.val
    let fUV X := Complex.log (a 0 X / a 0 0) - response.ultraviolet X
    let fReg j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X) -
      response.scaleTerm j X
    let stopped := physicalT3NativeStoppedPolynomial p.G A u J selected (UV 0)
    ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
    S8StoppedTerminalChartAt p.G A u J selected UV Q lo κ ρ rChart M Berr c →
    (S8StoppedTerminalChartAt p.G A u J selected UV Q lo κ ρ rChart M Berr c →
      S8StoppedRawVacuumAt (β := β) (ξ := p.ξ.val) p.hT p.G p.frame O (S.P.cut p.i)
        rUV u selected E D Δ Cdet η) →
    Cchart * ‖Q‖ ≤ ε → Dterm * (p.T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε →
    Nonempty (HmsosSampledScalarTaylorRows E rUVRows KUV (Real.exp (-c * Real.sqrt wind)) fUV) →
    (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E rReg KReg (dyadicSourceTerm (1 / 2) c wind j) (fReg j))) →
    ‖physicalT3SourceStoppedAction stopped‖ ≤ C₀ →
    (∀ X, ‖X‖ ≤ rChart → GrassmannEven (UV X) ∧ ∀ j ≤ J, a j X ≠ 0) →
    (∀ X, ‖X‖ ≤ rResponse → ‖response.ultraviolet X‖ ≤ 2) →
    ‖KernelChart.z (u J).1‖ ≤ 1 / 4 ∧
    S8StoppedTerminalChartAt p.G A u J selected UV Q lo κ ρ R M Berr c ∧
    S8StoppedRawVacuumAt (β := β) (ξ := p.ξ.val) p.hT p.G p.frame O (S.P.cut p.i)
      rUV u selected E D Δ Cdet η ∧
    Cchart * ‖Q‖ ≤ ε ∧ Dterm * (p.T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε ∧
    Nonempty (HmsosSampledScalarTaylorRows E R K (Real.exp (-c * Real.sqrt wind)) fUV) ∧
    (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E R K (dyadicSourceTerm (1 / 2) c wind j) (fReg j))) ∧
    ‖physicalT3SourceStoppedAction stopped‖ ≤ C₀ ∧
    ∀ X, ‖X‖ ≤ R → ‖X‖ ≤ response.smallerRadius ∧ GrassmannEven (UV X) ∧
      (∀ j ≤ J, a j X ≠ 0) ∧ ‖response.ultraviolet X‖ ≤ 2 := by
  intro join R K O A u J D UV a wind fUV fReg stopped hz hTerminal hVac hSmall hLarge
    hUVRows hRegRows hConn hAug hBound
  obtain ⟨_, _, _, hDisc, hJoin⟩ := join.choose_spec.choose_spec
  have hWeight (j : ℕ) : 0 ≤ dyadicSourceTerm (1 / 2) c wind j := by
    unfold dyadicSourceTerm dyadicWeight
    positivity
  obtain ⟨hChart', hUV', hReg'⟩ :=
    hJoin p.G A u UV J selected Q hTerminal (Real.exp_pos _).le (fun j _ => hWeight j)
      hUVRows hRegRows
  refine ⟨hz, hChart', hVac hTerminal, hSmall, hLarge, hUV', hReg', hConn, ?_⟩
  intro X hX
  have hXResponse := hX.trans (hDisc.trans (min_le_right rChart rResponse))
  obtain ⟨hEven, hNonzero⟩ := hAug X (hX.trans (hDisc.trans (min_le_left rChart rResponse)))
  exact ⟨hXResponse.trans hRadius, hEven, hNonzero, hBound X hXResponse⟩

end TiltedIsing.Impl.RG.Packet3

end
