-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAnalyticCutoffOnSelected
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrenceRegularity
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedProducedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits

/-! # The analytic cutoff read from the selected ordinary cap -/

public section

open Filter
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The selected ordinary cap supplies the cutoff-free signed vacua on
the prescribed moving ratios, giving the analytic cutoff passage for
every supported profile. -/
theorem selectedFiniteWindow_analyticCutoff_of_flatBeta_and_physicalBall
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ε Cflat rFlat dZ : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
        ∀ {n : ℕ} (ω : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L ω p R₀) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (r : ℝ),
        Packet9FourierSupportedIn r J →
        let F := packet9BareProfileFourier J (packet9InitialDensity D g)
        let value L := gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian (g : ℂ) (fun k => Z i g k L) F j L
        ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (value L) 0 ∧ ∀ hL : 0 < L,
          (∀ᶠ N : ℕ in atTop, AnalyticAt ℂ (shell ⟨D,L,hL,N⟩ g F j) 0) ∧
          Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j))
            atTop (𝓝 (gmt20MixedDerivative (value L))) := by
  let H := 20*Real.sqrt stagedWordConst
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨κ,dC,C,hκ,hdC,hC,HC⟩ := selectedStagedOrdinaryCap_of_flatBeta P D₀
    ε hε hsmall H hH Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨t,ht,HA⟩ := packet9_selectedAnalyticCutoff_of_cap_and_telescope P
  obtain ⟨dT,hdT,HT⟩ := packet9_selectedJointStopTelescope_of_flatBeta_and_physicalBall P D₀
    ε Cflat rFlat hε hsmall hCflat hrFlat hFlat hR₀
    (fun i L hL hSide => hBall i hL hSide Fin.elim0 Fin.elim0)
  obtain ⟨dK,hdK,HK⟩ := selectedStagedStoppedLevelOrders_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  let dCap := t/(C+1)
  have hdCap : 0 < dCap := div_pos ht (by linarith)
  have hdR : 0 < (R₀ : ℝ) := by exact_mod_cast hR₀
  let d := min (min dC dCap) (min (min dT dK) (min dZ R₀))
  refine ⟨d,lt_min (lt_min hdC hdCap) (lt_min (lt_min hdT hdK) (lt_min hdZ hdR)),?_⟩
  intro i g hg D m J j r hJ F value
  have hgC := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgCap := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgT := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgK := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hgZ := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgR := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hSmall : C*|g| ≤ t := by
    have h := (lt_div_iff₀ (by linarith : 0 < C+1)).mp hgCap
    nlinarith only [h,abs_nonneg g]
  have hCap : Packet9StagedOrdinaryCap D g J H κ t := by
    filter_upwards [HC i g hgC] with L hL hpos
    filter_upwards [hL hpos] with N hN w k hk
    exact (hN F k hk).trans (ENNReal.ofReal_le_ofReal hSmall)
  have hT := HT i g hgT
  have hStep : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop, StagedStepGuards ⟨D,L,hL,N⟩ g := by
    filter_upwards [hT,HK i g hgK] with L hL hK hpos
    filter_upwards [hL hpos,hK hpos] with N hT hK
    intro k hk
    exact ⟨(hT.1 k hk).trans (by norm_num),fun _ => (finiteWindow_kineticSuccessor_of_p267Step (hK k hk)).2.1⟩
  have hTel := hT.mono fun _ hL hpos => (hL hpos).mono fun _ h => h.2 F
  have hR : ‖(g : ℂ)‖₊ < R₀ := by
    change (‖(g : ℂ)‖₊ : ℝ) < (R₀ : ℝ)
    simpa only [coe_nnnorm,Complex.norm_real,Real.norm_eq_abs] using hgR
  exact HA i g J j (Z i g) H κ t le_rfl hκ.le le_rfl (hBall i) hR hJ hStep hCap hTel (hCut i g hgZ)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
