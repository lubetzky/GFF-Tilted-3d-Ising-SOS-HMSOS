-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSupplySelectedTwoSourcePlane
import TiltedIsing.Impl.RG.WardPrefixVolumeCompact

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnSelectedTwoSourcePlane
public import TiltedIsing.Impl.Reference.C3WardCalibratedAnalytic
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Ward supply from the unified selected plane and the terminal estimate -/

public section

open Filter Set
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open scoped NNReal

/-- The tested UV and fixed-stop volume limits on the selected chart
family leave the geometric retained-terminal estimate as the remaining
Ward input to the unified corollary. -/
theorem packet8WardSupply_selectedTwoSourcePlane_of_terminalBound
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistory
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hS : ∀ F hF, SelectedTwoSourcePlane (I F hF)) →
    (hTerminalBound : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P)) := by
  intro hSelected I hCaps hS hTerminalBound
  apply packet8WardSupply_selectedTwoSourcePlane_of_testedLimits hBulk hL hksw hPrinted hS
  intro F hF
  let A := (I F hF).hRun.selection
  by_cases hIndex : Nonempty ((I F hF).weights.weights × DressedSourceParameter A.s.val A.b)
  · let i₀ := Classical.choice hIndex
    let D₀ := packet7C3SelectedChart A.P i₀
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    have hlo : 0 < A.s.val / (4 * (1 + A.b * A.s.val)) :=
      div_pos A.s.property (mul_pos (by norm_num)
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg A.P.hb.le A.s.property.le)))
    obtain ⟨Rv, hRv, hVolume⟩ := packet8WardPrefix_volume_on_compact_of_signedUV
      D₀ (packet7C3SelectedChart_profile A.P i₀) ((packet7C3Parameters D₀).toWard 0)
      (hi := 1 / 2) hlo (pow_pos A.s.property 2) ε hε hsmall
    obtain ⟨Rb, capb, hRb, hcapb, hB⟩ := hTerminalBound F hF
    obtain ⟨Ru, hRu, capu, hcapu, hU⟩ := hS F hF
    refine ⟨min Rb (min Rv (Ru : ℝ)), min capb capu,
      lt_min hRb (lt_min hRv (NNReal.coe_pos.mpr hRu)), lt_min hcapb hcapu, ?_⟩
    intro i D g r hg hr hrc hRatio hVac a b ψ J₁ J₂ hTest J f₁ f₂ S T φ value
    have hgB := Metric.ball_subset_ball (min_le_left _ _) hg
    have hgV := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hg
    have hgU : ‖(g : ℂ)‖₊ < Ru := NNReal.coe_lt_coe.mp (by
      rw [coe_nnnorm]
      exact mem_ball_zero_iff.mp
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hg))
    refine ⟨hB i g r hgB hr (hrc.trans (min_le_left _ _)) hRatio hVac a b ψ J₁ J₂ hTest, ?_⟩
    obtain ⟨⟨d⟩, hUV, _⟩ := hU i g hgU
    have hSupport : Packet9FourierSupportedIn capu J :=
      packet9FourierSupportedIn_labelled (fun i c k hk =>
        packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTest⟩ i c k
          ((hrc.trans (min_le_right _ _)).trans hk)) a b
    obtain ⟨_, hN, hL⟩ := hUV d J hSupport
    have hSigned := hL.congr' (hN.mono fun _ h => h.limUnder_eq :
      packet9UVScalarDFLim D g J =ᶠ[atTop] packet9UVScalarAt D g J)
    have hUVPlane : Tendsto (packet9UVScalarAt D g J) atTop (𝓝 (packet9PlaneUVScalar D g J)) := by
      rw [packet9PlaneUVScalar_eq_limUnder, hSigned.limUnder_eq]
      exact hSigned
    exact hVolume D (packet7C3SelectedChart_profile A.P i)
      (packet7C3SelectedChart_gaussianWidth_mem_compact A.P i).2
      (packet7W4_selectedChart_discriminant_ge A.P i) g r hgV hRatio hVac a b ψ J₁ J₂ hTest hUVPlane
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun i => ?_⟩
    exact (hIndex ⟨i⟩).elim

#check fun hBulk hL hksw hPrinted hDensity hS hTerminalBound =>
  coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_selectedTwoSourcePlane
    hBulk hL hksw hPrinted hDensity hS
    (packet8WardSupply_selectedTwoSourcePlane_of_terminalBound
      hBulk hL hksw hPrinted hS hTerminalBound)

end TiltedIsing.Impl.RG.Weak51
