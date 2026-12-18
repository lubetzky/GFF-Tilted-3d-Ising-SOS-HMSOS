-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportBalancedTerminal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularShellRows

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- A common packing radius and row constant for the ultraviolet and
regular Taylor rows, the response, and the terminal chart. This choice
only uses the support and the input radii and constants. -/
theorem s8Stopped_commonDisc_of_chartAndTaylorRadii
    (E : Finset CoefficientRgEdge) {rUV rReg rChart rResponse KUV KReg : ℝ}
    (hUV : 0 < rUV) (hReg : 0 < rReg) (hChart : 0 < rChart)
    (hResponse : 0 < rResponse) (hKUV : 0 < KUV) (hKReg : 0 < KReg) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧ r ≤ rResponse ∧
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (J : ℕ) (selected : Fin 2 → Fin G.modes)
      (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
      {lo κ ρ M Berr c : ℝ},
    S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ rChart M Berr c →
    ∀ {fUV : CoefficientRgFiniteSource E → ℂ} {fReg : ℕ → CoefficientRgFiniteSource E → ℂ}
      {dUV : ℝ} {dReg : ℕ → ℝ},
    0 ≤ dUV → (∀ j < J, 0 ≤ dReg j) →
    Nonempty (HmsosSampledScalarTaylorRows E rUV KUV dUV fUV) →
    (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E rReg KReg (dReg j) (fReg j))) →
    S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ r M Berr c ∧
    Nonempty (HmsosSampledScalarTaylorRows E r K dUV fUV) ∧
    (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E r K (dReg j) (fReg j))) := by
  let K := max KUV KReg
  have hK : 0 < K := hKUV.trans_le (le_max_left ..)
  let pack := 1 / (2 * ((E.card : ℝ) + 1) * K)
  have hpack : 0 < pack := by dsimp [pack]; positivity
  let r := min (min rChart rResponse) (min (min rUV rReg) pack)
  have hr : 0 < r := lt_min (lt_min hChart hResponse) (lt_min (lt_min hUV hReg) hpack)
  have hrChart : r ≤ rChart := (min_le_left ..).trans (min_le_left ..)
  have hrResponse : r ≤ rResponse := (min_le_left ..).trans (min_le_right ..)
  have hrUV : r ≤ rUV := (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  have hrReg : r ≤ rReg := (min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hrPack : r ≤ pack := (min_le_right ..).trans (min_le_right ..)
  have hpackDen : 0 < 2 * ((E.card : ℝ) + 1) * K := by positivity
  have hPack := (le_div_iff₀ hpackDen).mp hrPack
  have hPacking : (E.card : ℝ) * K * r ≤ 1 / 2 := by
    nlinarith only [hPack, mul_nonneg hK.le hr.le]
  refine ⟨r, K, hr, hK, hPacking, hrResponse, ?_⟩
  intro T G A u UV J selected Q lo κ ρ M Berr c hTerminal fUV fReg dUV dReg hdUV hdReg hRows hRegular
  obtain ⟨hGeo, hCurv, hBalanced, hOrd, hScale, hPrefix⟩ := hTerminal
  refine ⟨⟨hGeo, hCurv, hBalanced, hOrd, hScale, fun X hX => hPrefix X (hX.trans hrChart)⟩, ?_, ?_⟩
  · obtain ⟨rows⟩ := hRows
    let wide := hmsosSampledScalarTaylorRows_mono (B' := K) rows hKUV.le (le_max_left ..) hdUV
    exact ⟨⟨wide.coefficient, wide.bound, fun X hX => wide.expansion X (hX.trans hrUV)⟩⟩
  · intro j hj
    obtain ⟨rows⟩ := hRegular j hj
    let wide := hmsosSampledScalarTaylorRows_mono (B' := K) rows hKReg.le (le_max_right ..) (hdReg j hj)
    exact ⟨⟨wide.coefficient, wide.bound, fun X hX => wide.expansion X (hX.trans hrReg)⟩⟩

end TiltedIsing.Impl.RG.Packet3

end
