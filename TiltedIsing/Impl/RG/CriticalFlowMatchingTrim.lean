-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CriticalFlowMatchingReadout
import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-! # The trim removes the compensation carry -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The norm of the endpoint after subtracting the explicit on-site
compensator pays for its initial trim. The moment reserve is chosen
before the native chart and does not involve the matching depth. -/
theorem physicalPacketFour_initialTrim_of_compensatorRemainder :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κmax →
    ∃ C : ℝ, 0 < C ∧ ∀ (D : AdaptedInfraredCutoffData)
      (U : JetKernel D.shell.p) (y : PhysicalChartParameter) (sOuter ρ d : ℝ),
      0 < ρ → 0 ≤ d →
      let s := infraredScale D.shell 0
      let V := coefficientRgCompensatedInitialInteraction U sOuter y
      U.normAt (2 * κ) (2 * ρ) s ≤ ENNReal.ofReal d →
      (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt κ ρ s ≤
        ENNReal.ofReal (C * d) := by
  letI sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS, κmax, hcS, hκmax, hTrim⟩ := @JetKernel.trim_initialMomentNorm_le sampler
  refine ⟨κmax, hκmax, fun κ hκ hκ' => ?_⟩
  obtain ⟨C, hC, hMom⟩ := physicalT2_initialMomentNorm_le_reserve κ hκ
  have hcS' : 0 < cS := zero_lt_one.trans_le hcS
  refine ⟨3 * cS * C, mul_pos (mul_pos (by norm_num) hcS') hC, ?_⟩
  intro D U y sOuter ρ d hρ hd s V hU
  let J := JetKernel.localize D.shell.p sOuter (coefficientRgCompensatingJet y)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hf : U.FiniteAt (2 * κ) (2 * ρ) s := hU.trans_lt ENNReal.ofReal_lt_top
  have hJ : J.FiniteAt (2 * κ) (2 * ρ) s :=
    (JetKernel.localize_isOnsite D.shell.p sOuter (coefficientRgCompensatingJet y)).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt D.shell.p sOuter (coefficientRgCompensatingJet y))
      (2 * κ) (2 * ρ) s
  rw [← coefficientRgReferenceSampler_trim]
  have hEq : V.trim D.shell 0 = U.trim D.shell 0 := by
    change (U.add J).trim D.shell 0 = _
    rw [JetKernel.trim_add_of_finiteAt hf hJ (by positivity) (by positivity) hs D.shell 0
      (coefficientRgReferenceSampler_valid D 0),
      show J.trim D.shell 0 = JetKernel.zero D.shell.p from JetKernel.trim_localize _ _ _ _ _]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  rw [hEq]
  have hM := (hMom U ρ s hρ.le hs).trans (mul_le_mul_right hU (ENNReal.ofReal C))
  obtain hK := hTrim κ hκ.le hκ' D.shell 0 (coefficientRgReferenceSampler_valid D 0)
    ρ D.shell.p U
  refine hK.trans ((mul_le_mul_right hM (ENNReal.ofReal (3 * cS))).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hcS'.le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hcS'.le) hC.le)]

/-- One norm of the corrected kernel after subtracting the compensator
pays for the actual trim, the initial quartic, and the matching-map
readout. The common constant precedes the point of the cold ball. -/
theorem physicalPacketFour_readoutBudgets_of_compensatorRemainder :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κmax →
    ∃ C : ℝ, 0 < C ∧ ∀ (D : AdaptedInfraredCutoffData)
      (V : JetKernel D.shell.p) (y : PhysicalChartParameter) (ρ d : ℝ),
    1 ≤ ρ → 0 ≤ d →
    let s := infraredScale D.shell 0
    let J := JetKernel.localize D.shell.p (2*s) (coefficientRgCompensatingJet y)
    let L := V.localReadout (infraredScale (criticalHalfCutoff D).shell 0)
    (V.add (J.smul (-1))).normAt (2*κ) (2*ρ) s ≤ ENNReal.ofReal d →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt κ ρ s ≤ ENNReal.ofReal (C*d) ∧
      |L.quartic.re| ≤ C*d ∧
      ‖packetFourMatchingParameter (criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2)) - y‖ ≤ C*d := by
  obtain ⟨κmax,hκmax,hTrim⟩ := physicalPacketFour_initialTrim_of_compensatorRemainder
  refine ⟨κmax,hκmax,fun κ hκ hκ' => ?_⟩
  obtain ⟨C₁,hC₁,hT⟩ := hTrim κ hκ hκ'
  obtain ⟨C₂,hC₂,hR⟩ := physicalPacketFour_coldReadout_le_of_remainderNorm (2*κ) (by positivity)
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  intro D V y ρ d hρ hd s J L hU
  let U := V.add (J.smul (-1))
  have he : coefficientRgCompensatedInitialInteraction U (2*s) y = V := by
    apply JetKernel.ext_value
    funext n a x
    change V.value n a x + (-1)*J.value n a x + J.value n a x = V.value n a x
    ring
  have hTrim := hT D U y (2*s) ρ d (zero_lt_one.trans_le hρ) hd hU
  obtain ⟨hPlus,hQuartic⟩ := hR D U y (2*ρ) d (by linarith) hd hU
  rw [he] at hTrim hPlus hQuartic
  have ha := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hd
  have hb := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hd
  exact ⟨hTrim.trans (ENNReal.ofReal_le_ofReal ha),hQuartic.trans hb,hPlus.trans hb⟩

end TiltedIsing.Impl.RG.Packet3
