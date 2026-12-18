-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FlatReference
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3ResidualTwoHistory
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledEstimates
import TiltedIsing.Impl.RG.CoefficientRgSampledCompactReferenceBounds

/-! # Full-scale C3 two-history estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51 TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal

/-- Combine the residual and flat estimates on each full-scale C3 chart.
The cutoff, endpoint budget and activity caps are uniform over the member. -/
theorem physicalPacketFive_c3TwoHistory_of_externalInputs
    (E : InfraredShellData) (F : TemperatureIndexedFamily (ℝ × ℝ))
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hPrinted : GMT17Proposition10Input)
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ S B e₀ δ₀ C : ℝ, 0 < S ∧ 0 < B ∧ 0 < e₀ ∧ 0 < δ₀ ∧ 0 < C ∧
      ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : C3FirstStepMember W support s b),
        s.val ≤ S → b ≤ B →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := P.O i y
          ∀ (V : JetKernel D.shell.p) (e r δ : ℝ), 0 < e → e ≤ e₀ → 0 ≤ r →
            0 ≤ δ → δ ≤ δ₀ →
            (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
              κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
            SourceCausalCriticalTwoHistory D V e r δ C := by
  obtain ⟨Sr, er, δ₀, A, hSr, her, hδ₀, hA, κ, ρ, hκ, hκmax, hρ, hResidual⟩ :=
    physicalPacketFive_c3realResidualTwoHistory_on_member support hsupport κmax
  obtain ⟨Sd, ed, _, M, hSd, hed, _, hM, hTerminal⟩ :=
    physicalPacketFive_c3ReferenceTerminalEstimates support hsupport
  obtain ⟨Sf, B, ef, Cs, hSf, hB, hef, hCs, hFlat⟩ :=
    physicalPacketFive_c3FlatReference_of_externalInputs E F W hexistence hparity hPrinted
  let Cd := 5 * Cs + M
  have hCd : 0 ≤ Cd := add_nonneg (mul_nonneg (by norm_num) hCs.le) hM
  let C := A + max Cs (Cd * criticalFlowHistoryDecayConstant)
  have hC : 0 < C := add_pos hA (hCs.trans_le (le_max_left _ _))
  refine ⟨min Sr (min Sd Sf), B, min er (min ed (ef / 2)), δ₀, C,
    lt_min hSr (lt_min hSd hSf), hB, lt_min her (lt_min hed (half_pos hef)),
    hδ₀, hC, κ, ρ, hκ, hκmax, hρ, ?_⟩
  intro s b P hs hb i y D V e r δ he he₀ hr hδ hδsmall hV
  simp only [le_min_iff] at hs he₀
  obtain ⟨hsr, hsd, hsf⟩ := hs
  obtain ⟨heR, heD, heF⟩ := he₀
  have hFlatValue (j : ℕ) (t : ℝ) (ht : |t| ≤ 2 * e) :
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        Cs * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) :=
    (hFlat P hsf hb i y t (ht.trans (by linarith)) j).trans_eq
      (congrArg (Cs * |t| ^ 2 * ·)
        ((Real.rpow_natCast _ _).symm.trans (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm))
  have hDerivative j t (ht : |t| ≤ 2 * e) :=
    (hTerminal W s b P hsd i y).2 j t
      (ht.trans (mul_le_mul_of_nonneg_left heD (by norm_num)))
  have hFlatDiff := coefficientRgSampledFlatDifference_of_commonDerivatives
    (fun (_ : Unit) j q => normalizedPureReferenceBeta D (fun _ => q) j)
    hCs.le hM he (fun _ => hFlatValue) (fun _ => hDerivative) ()
  exact criticalSampledTwoHistory_of_residual_and_flatBounds D
    (fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j))
    he hr hδ hA.le hCs.le hCd
    (fun t ht j => hFlatValue j t (ht.trans (by linarith))) hFlatDiff
    (hResidual W s b P hsr i y V e r δ he heR hr hδ hδsmall hV)

end TiltedIsing.Impl.RG.Packet3
