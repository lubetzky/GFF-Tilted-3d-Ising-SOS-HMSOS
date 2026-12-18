-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceBulkShells
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMatchedBudgetInduction
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2TwoShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # The cold prepared norm from the causal match on the corrected seed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PhysicalT3Successor
open scoped ENNReal

/-- A stronger spatial and degree reserve on the corrected endpoint pays
both cold trims at the first positive shell. The argument measures the
untrimmed output with the incoming spatial weight before applying the fixed
trim, and uses the same actual outgoing field divisor in both contractions. -/
theorem physicalT3_nativeFirstTrim_of_coldSeed :
    ∃ κCap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κCap →
    ∀ {ρ c₁ cΓ : ℝ}, 1 ≤ ρ → 0 < c₁ → 0 < cΓ → 4*(Real.sqrt cΓ/ρ) ≤ 1/4 →
    ∃ Cinput Ctrim : ℝ, 0 < Cinput ∧ 0 < Ctrim ∧
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p),
      let D := physicalNativeShellChart A
      let s := infraredScale D.shell
      let g := PhysicalT2BulkHistory.shells A V
      let H := PhysicalT2BulkHistory.prescription A V
      let ζ := PhysicalT2BulkHistory.divisor A V 0
      let N := PhysicalT2BulkHistory.normalized A V
      let S := coefficientRgSampledIntegratedKernel D g H V
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      SourceRGShellBounds D 0 (Real.sqrt 2 * κ) c₁ cΓ (g 0) →
      ‖ζ - 1‖ ≤ 1/96 →
      ∀ x : ℝ, 0 ≤ x → (c₁/cΓ)*(Cinput*x) ≤ 1 →
      V.normAt (2 * (Real.sqrt 2 * κ)) (2*ρ) (s 0) ≤ ENNReal.ofReal x →
      ((N 1).trim D.shell 1).normAt κ ρ (s 1) ≤ ENNReal.ofReal (Ctrim * x) ∧
      ((S 1).trim D.shell 1).normAt κ ρ (s 1) ≤ ENNReal.ofReal (Ctrim * x) := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS, κTrim, hcS, hκTrim, hTrim⟩ := JetKernel.trim_normAt_le
  obtain ⟨κInput, hκInput, hInput⟩ := physicalT2_initialInputs_uniform
  have hRoot : 0 < Real.sqrt 2 := by positivity
  refine ⟨min κTrim (κInput / Real.sqrt 2), lt_min hκTrim (div_pos hκInput hRoot), ?_⟩
  intro κ hκ hκle ρ c₁ cΓ hρ hc₁ hcΓ hGram
  let κWide := Real.sqrt 2 * κ
  have hWide : 0 < κWide := mul_pos hRoot hκ
  have hWideCap : κWide ≤ κInput := by
    rw [show κWide = κ * Real.sqrt 2 by dsimp [κWide]; ring]
    exact (le_div_iff₀ hRoot).mp (hκle.trans (min_le_right ..))
  obtain ⟨Cinput, hCinput, hInput⟩ := hInput κWide hWide hWideCap ρ hρ
  obtain ⟨m₁, m₂, hm₁, _, hTrim⟩ := hTrim κ hκ (hκle.trans (min_le_left ..))
  let cR := 6 * cS * max m₁ m₂
  let L := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ/ρ)^2
  have hcR : 0 < cR := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hcS))
    (zero_lt_one.trans_le (hm₁.trans (le_max_left ..)))
  have hL : 0 < L := by
    dsimp only [L]
    exact add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _))
  refine ⟨Cinput, cR * (L * Cinput), hCinput, mul_pos hcR (mul_pos hL hCinput), ?_⟩
  intro A V D s g H ζ N S sampler
  let _ : JetSamplingKernel := sampler
  intro hShell hDiv x hx hSmall hSeed
  have hReserve : (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    linarith only [jetSharp_normalization_reserve ζ hDiv, hGram]
  obtain ⟨hV, hS₀⟩ := hInput D V g H x hx rfl hSeed
  have step (U : JetKernel D.shell.p) (hU : U.normAt κWide ρ (s 0) ≤ ENNReal.ofReal (Cinput*x)) :
      ((sourceRGGaussianStep D g 0 U).normalize ζ).normAt κWide ρ (s 1) ≤
        ENNReal.ofReal (L * (Cinput*x)) :=
    physicalT2_normalizedStep_norm_le D g 0 U ζ (zero_lt_one.trans_le hρ)
      hShell hDiv hReserve (mul_nonneg hCinput.le hx) hSmall hU
  have hNative : N 1 = (sourceRGGaussianStep D g 0 V).normalize ζ := by
    have hRaw := PhysicalT2BulkHistory.raw_eq A V 0
    rw [show PhysicalT2BulkHistory.input A V 0 = V from physicalT2_firstInput A V _] at hRaw
    exact congrArg (fun U : JetKernel D.shell.p => U.normalize ζ) hRaw
  have hSampled : S 1 =
      (sourceRGGaussianStep D g 0 (sourceRGSampledSourceFreeInput D g H V 0)).normalize ζ :=
    coefficientRgSampledIntegratedKernel_succ D g H V 0
  have trim (U : JetKernel D.shell.p) (hU : U.normAt κWide ρ (s 1) ≤ ENNReal.ofReal (L*(Cinput*x))) :
      (U.trim D.shell 1).normAt κ ρ (s 1) ≤ ENNReal.ofReal (cR * (L * Cinput) * x) := by
    have h := hTrim D.shell 0 (coefficientRgReferenceSampler_valid D 1) ρ D.shell.p U
    rw [coefficientRgReferenceSampler_trim D U 1, U.pretrimNorm_eq_normAt_sqrt_two,
      ← infraredScale_succ] at h
    refine (h.trans (mul_le_mul_right hU _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hcR.le]
    congr 1
    ring
  refine ⟨trim _ ?_, trim _ ?_⟩
  · rw [hNative]
    exact step V hV
  · rw [hSampled]
    exact step _ hS₀

/-- The matched-history induction turns the cold corrected seed into the
cold prepared norm at every depth. The extra reserve at the seed pays
the first native and sampled trims. Both use the actual divisor from
the finite base on the same corrected interaction as the causal match. -/
theorem physicalT3_nativePreparedNorm_of_matchedSeed_and_baseBudget :
    ∃ κCap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κCap →
    ∃ cR > (0 : ℝ), ∀ {ρ c₁ cΓ : ℝ}, 1 ≤ ρ → 0 < c₁ → 0 < cΓ →
      4 * (Real.sqrt cΓ / ρ) ≤ 1/4 →
      (2 : ℝ)^(-(15/16 : ℝ)) + 4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2 ≤ 7/8 →
    ∃ cap Cinput Ctrim : ℝ, 0 < cap ∧ 0 < Cinput ∧ 0 < Ctrim ∧
    ∀ {δ Bseed Btrim C r η ε cP : ℝ}, 0 < δ → 0 ≤ Bseed → 0 < Btrim →
      0 ≤ C → 0 < r → Btrim * δ ≤ cap → Btrim * δ ≤ (6*ρ^2+ρ^4)*ε →
      (6*ρ^2+ρ^4) * (2*C) ≤ Btrim → Ctrim * Bseed ≤ Btrim →
      (c₁/cΓ) * (Cinput * (Bseed * δ)) ≤ 1 →
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw),
      let D := physicalNativeShellChart A
      let g := PhysicalT2BulkHistory.shells A V
      let s := infraredScale D.shell
      ∀ {κFlow ρFlow : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
        O.FlowIsCausal → V.PhysicalReal → O.initialInteraction = V → O.UniformBounds C r →
        O.dBeta ≤ δ → C*O.dBeta^2 ≤ η →
        IncomingHistoryControls A V K κ ρ c₁ cΓ cP η ε →
        (∀ j ≤ 1, IncomingBudget A V K κ ρ c₁ cΓ η ε j) →
        SourceRGShellBounds D 0 (Real.sqrt 2 * κ) c₁ cΓ (g 0) →
        V.normAt (2 * (Real.sqrt 2 * κ)) (2*ρ) (s 0) ≤ ENNReal.ofReal (Bseed * δ) →
        ∀ j, (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) ≤
          ENNReal.ofReal ((Bseed + (6*ρ^2+ρ^4)*(2*C) + Btrim) * δ) := by
  obtain ⟨κCap, hκCap, hInd⟩ := incomingBudgets_and_bulkDictionary_through_of_matchedSeed
  obtain ⟨κBase, hκBase, hTrim⟩ := physicalT3_nativeFirstTrim_of_coldSeed
  refine ⟨min κCap κBase, lt_min hκCap hκBase, ?_⟩
  intro κ hκ hκle
  obtain ⟨cR, hcR, hInd⟩ := hInd κ hκ (hκle.trans (min_le_left ..))
  refine ⟨cR, hcR, ?_⟩
  intro ρ c₁ cΓ hρ hc₁ hcΓ hGram hGap
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨cap, hcap, hInd⟩ := hInd hρpos hc₁.le hcΓ hGram hGap
  obtain ⟨Cinput, Ctrim, hCinput, hCtrim, hTrim⟩ :=
    hTrim κ hκ (hκle.trans (min_le_right ..)) hρ hc₁ hcΓ hGram
  refine ⟨cap, Cinput, Ctrim, hcap, hCinput, hCtrim, ?_⟩
  intro δ Bseed Btrim C r η ε cP hδ hBseed hBtrim hC hr hCap hε hLocalCap hTrimCap hSmall
    A V K D g s κFlow ρFlow O hCausal hReal hSeed hUniform hDecay hRatio hHistory hBase hShell hNormWide
  have hδSeed := mul_nonneg hBseed hδ.le
  have hDiv := (hHistory.shell 0 (hBase 0 (by omega))).2.2.2
  obtain ⟨hTrimN, hTrimS⟩ := hTrim A V hShell hDiv (Bseed * δ) hδSeed hSmall hNormWide
  have hBound : ENNReal.ofReal (Ctrim * (Bseed * δ)) ≤ ENNReal.ofReal (Btrim * δ) := by
    rw [← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hTrimCap hδ.le)
  have hs₀ : 0 ≤ s 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  have hWide : κ ≤ 2 * (Real.sqrt 2 * κ) := by
    have hRoot : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hRoot hκ.le, hκ]
  have hNorm : V.normAt κ ρ (s 0) ≤ ENNReal.ofReal (Bseed * δ) :=
    ((V.normAt_le_of_spatialWeight_le (ρ := ρ) (s := s 0) hs₀ hWide).trans
      (V.normAt_le_of_degreeWeight_le (s := s 0) hs₀ hρpos.le (by linarith))).trans hNormWide
  have hLocal : (6*ρ^2+ρ^4) * (2*(C*O.dBeta)) ≤ Btrim * δ := calc
    _ ≤ (6*ρ^2+ρ^4) * (2*(C*δ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDecay hC) (by norm_num))
        (by positivity)
    _ = ((6*ρ^2+ρ^4) * (2*C)) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hLocalCap hδ.le
  have hThrough (k : ℕ) (hk : 1 ≤ k) :=
    hInd (mul_pos hBtrim hδ) hCap hε A V K cP 1 k (by decide) hk
      O hCausal hReal hSeed hUniform hr hLocal hRatio hHistory hBase (hTrimN.trans hBound) (hTrimS.trans hBound)
  apply PhysicalT2BulkHistory.preparedNorm_le_of_seed_local_trim A V κ ρ δ Bseed (2*C) Btrim
    hδ.le hBseed (by positivity) hBtrim.le hNorm
  · intro j
    have hD := (hThrough (j+1) (Nat.succ_le_succ (Nat.zero_le j))).2.2.2
    have hEstimate := physicalT3_nativeLocalMagnitude_le_of_matchedSeed_and_dictionary
      A V K (j+1) O hCausal hReal hSeed hUniform hr hD (j+1) (Nat.le_succ _)
    exact hEstimate.trans (by nlinarith only [mul_le_mul_of_nonneg_left hDecay hC])
  · intro j
    have hj := Nat.succ_le_succ (Nat.zero_le j)
    exact ((hThrough (j+1) hj).2.1 _ hj le_rfl).1

end TiltedIsing.Impl.RG.Packet3
