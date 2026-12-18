-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
import Mathlib.Tactic

/-! # Summed carry estimate in the source-anchored remainder weight -/

public section

namespace TiltedIsing.Impl.RG

/-- The actual causal normalization transports a summable anchored
remainder to the next scale with factor (289/512). This is the free
part of the transition, with the first-moment weight in the marginal
sector and the source-site reserve in every sector
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceAnchoredRemainderCarry_succ_of_causal
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C κ κa ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hκa : 0 ≤ κa) (hρ : 0 ≤ ρ)
    (j : ℕ) (K : SourceRGRawKernel) :
    let s := infraredScale D.shell j
    let F (i : SourceRGRawSourceIndex) :=
      sourceRGRawAnchoredRemainderWeight κ κa ρ s i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖
    let G (i : SourceRGRawSourceIndex) :=
      sourceRGRawAnchoredRemainderWeight κ κa ρ (infraredScale D.shell (j + 1)) i *
        ‖sourceRGRawNormalize (O.prescribedHistory.normalization j) K
          (2 * i.1 + 2) i.2.1 i.2.2‖
    Summable F → Summable G ∧ (∑' i, G i) ≤ (289 / 512) * ∑' i, F i := by
  intro s F G hF
  let a := ‖(O.prescribedHistory.normalization j)⁻¹‖
  have ha : a ≤ 17 / 16 := by
    have ht := O.sourceNormalization_inv_norm_le_of_causal hflow h (by linarith) j
    change a ≤ _ at ht
    linarith
  have hs : 0 ≤ s := by
    dsimp only [s, infraredScale]
    exact div_nonneg D.shell.dStar.property.le (by positivity)
  have hstep (i : SourceRGRawSourceIndex) : G i ≤ (289 / 512) * F i := by
    dsimp only [G, F]
    rw [infraredScale_succ, sourceRGRawNormalize, norm_mul, norm_pow,
      show (2 * i.1 + 2) / 2 = i.1 + 1 by omega, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (sourceRGRawAnchoredRemainderWeight_normalized_half_le hκ hκa hρ hs (norm_nonneg _) ha i)
      (norm_nonneg _)
  have hGn (i : SourceRGRawSourceIndex) : 0 ≤ G i := by
    dsimp only [G]
    have hs' : 0 ≤ infraredScale D.shell (j + 1) := by
      rw [infraredScale_succ]
      exact div_nonneg hs (by norm_num)
    unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hmajor := hF.mul_left (289 / 512 : ℝ)
  have hGs := hmajor.of_nonneg_of_le hGn hstep
  exact ⟨hGs, (hGs.tsum_le_tsum hstep hmajor).trans_eq tsum_mul_left⟩

end TiltedIsing.Impl.RG
