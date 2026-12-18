-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredRemainderSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import Mathlib.Tactic

/-! # Joint absolute mass of the raw outgoing branching columns -/

public section

namespace TiltedIsing.Impl.RG

/-- At a fixed shell the ordinary degree reserve passes an absolutely
summed family of marked fields through the raw signed outgoing
branching series. The count uses the same ordinary endpoint
and the successor remainder weight. This supplies absolute mass
for exchanging the marked coordinate with all outgoing colors and
positions (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceOutgoingBranchSeries_columns_of_discMass
    {I : Type*} {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (L : I → SourceRGRawKernel) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Summable (fun z : I × HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z.2 * ‖L z.1 z.2.1 z.2.2.1 z.2.2.2‖) →
    Summable (fun z : I × (Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t) =>
      ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value (L z.1) z.2‖) := by
  intro s ζ g V G hV hVbound hL
  obtain ⟨B, hB, hcount⟩ := hmsosSampledSourceUncenteredBranchSeries_of_degreeMass hκ
  let F (i : I) (z : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖L i z.1 z.2.1 z.2.2‖
  have hF (i : I) (z : HmsosSampledSourceCoefficient) : 0 ≤ F i z := by
    unfold F hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  obtain ⟨hRow, hSum⟩ :=
    (summable_prod_of_nonneg (fun z : I × HmsosSampledSourceCoefficient => hF z.1 z.2)).mp hL
  let T (i : I) := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value (L i)
  let b := (2 * B * (c₁ / cΓ) * M) * O.dBeta
  have hb : 0 ≤ b := by
    have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
    unfold b
    positivity [G.line_pos, G.gram_pos]
  have hT (i : I) :
      Summable (fun z => ‖T i z‖) ∧ (∑' z, ‖T i z‖) ≤ (b * s) * ∑' z, F i z := by
    obtain ⟨hm, hP, hle⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos (L i) (hRow i)
    let P (n : ℕ) := if 2 ≤ n then
      ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
        ∑' y, sourceRGChildMassTerm True (0 : Fin (n - 2 + 2)) κ s 0 (L i) y else 0
    let Q (n : ℕ) := if 2 ≤ n then
      s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
        ∑' y, sourceRGChildMassTerm True (0 : Fin (n - 2 + 2)) κ s 0 (L i) y) else 0
    have hQ n : Q n = s * P n := by
      by_cases hn : 2 ≤ n <;> simp only [P, Q, hn, ite_true, ite_false, mul_zero]
    have hPs : Summable Q := (hP.mul_left s).congr (fun n => (hQ n).symm)
    obtain ⟨hS, hlt⟩ := hcount O hcausal hnorm hnormSmall hρ hdegree hsmall j (L i)
      G hV hVbound hm hPs
    refine ⟨hS, hlt.trans ?_⟩
    change b * (∑' n, Q n) ≤ (b * s) * ∑' z, F i z
    simp_rw [hQ, tsum_mul_left, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg hb G.scale_pos.le)
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun i => (hT i).1, (hSum.mul_left (b * s)).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun i => (hT i).2)⟩

/-- Centered marked columns carry the finite outgoing raw mass
needed for the exact signed exchange. The quadratic subtraction
is applied in the incoming marked slot (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledOneSourceOutgoingBranchSeries_centeredColumns_of_weightedCoordinates
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) →
    let L (i : SourceRGRawSourceIndex) : SourceRGRawKernel := fun n α x =>
      v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x
    Summable (fun z : SourceRGRawSourceIndex ×
        (Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t) =>
      ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value (L z.1) z.2‖) := by
  intro s ζ g V G hV hVbound hv L
  exact hmsosSampledOneSourceOutgoingBranchSeries_columns_of_discMass O hcausal hnorm hnormSmall j
    hκ hρ hdegree hsmall hM L G hV hVbound
    (hmsosSampledSourceCenteredColumns_fullDiscMass_of_weightedCoordinates hκ.le hρ G.scale_pos U v hv)

end TiltedIsing.Impl.RG
