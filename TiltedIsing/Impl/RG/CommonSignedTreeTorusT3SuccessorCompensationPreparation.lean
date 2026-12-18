-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompensationCorrection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdinaryPreparations
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2TwoShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelLocalInputChart
import Mathlib.Tactic

/-! # Two spatial weights in the positive-depth preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The actual initial sampled input is the sum of the preparations
of each component with its own generated local readout. This retains
the component kernels for the following nonlinear contraction. -/
theorem physicalT3_initialSampledPreparation_split_of_twoWeights :
    ∃ κCap > (0 : ℝ),
    ∀ κFixed : ℝ, 0 < κFixed → κFixed ≤ κCap → ∀ ρ : ℝ, 1 ≤ ρ →
    ∃ CFixed > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κFixed →
    ∃ CWorking > (0 : ℝ),
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (J B : JetKernel D.shell.p)
      (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x),
    let s := infraredScale D.shell 0
    let V := J.add B
    H.localCoefficients 0 = V.localReadout s →
    J.normAt (2*κFixed) (2*ρ) s ≤ ENNReal.ofReal b →
    B.normAt (2*κ) (2*ρ) s ≤ ENNReal.ofReal x →
    ∃ J' B' : JetKernel D.shell.p,
      sourceRGSampledSourceFreeInput D g H V 0 = J'.add B' ∧
      J'.normAt κFixed ρ s ≤ ENNReal.ofReal (CFixed*b) ∧
      B'.normAt κ ρ s ≤ ENNReal.ofReal (CWorking*x) := by
  obtain ⟨cap, hcap, hInput⟩ := physicalT2_initialInputs_uniform
  refine ⟨cap, hcap, ?_⟩
  intro kF hkF hFCap ρ hρ
  obtain ⟨CF, hCF, hInputF⟩ := hInput kF hkF hFCap ρ hρ
  refine ⟨CF, hCF, ?_⟩
  intro kW hkW hle
  obtain ⟨CW, hCW, hInputW⟩ := hInput kW hkW (hle.trans hFCap) ρ hρ
  refine ⟨CW, hCW, ?_⟩
  intro D g H J B b x hb hx s V hH hJ hB
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hp : 0 < ρ := zero_lt_one.trans_le hρ
  let HJ : JetKernelPrescribedHistory := ⟨fun _ => J.localReadout s, fun _ => 1⟩
  let HB : JetKernelPrescribedHistory := ⟨fun _ => B.localReadout s, fun _ => 1⟩
  obtain ⟨hJF,hJP⟩ := hInputF D J g HJ b hb rfl hJ
  obtain ⟨hBW,hBP⟩ := hInputW D B g HB x hx rfl hB
  have hj : J.FiniteAt kW ρ s :=
    ((J.normAt_le_of_spatialWeight_le hs.le hle).trans hJF).trans_lt ENNReal.ofReal_lt_top
  have hb' : B.FiniteAt kW ρ s := hBW.trans_lt ENNReal.ofReal_lt_top
  have hL : H.localCoefficients 0 = (J.localReadout s).add (B.localReadout s) :=
    hH.trans (hj.localReadout_add hb' hkW hp hs s)
  let Q : JetKernelTreeNormParameters := ⟨kW, ρ, s, hp, hs⟩
  have hEmbed (a b : JetLocalCoefficients) :
      JetKernel.localize D.shell.p (infraredScale D.shell 0) (a.add b) =
        (JetKernel.localize D.shell.p (infraredScale D.shell 0) a).add
          (JetKernel.localize D.shell.p (infraredScale D.shell 0) b) := by
    have hDecode (l : JetLocalCoefficients) : jetFlowLocalDecode (jetFlowLocalEncode l) = l := by
      cases l
      rfl
    have hEncode : jetFlowLocalEncode (a.add b) = jetFlowLocalEncode a + jetFlowLocalEncode b := rfl
    have h := congrArg (fun K : JetKernelFiniteInputSpace D.shell.p Q => K.val)
      ((jetKernelLocalInputLinear D.shell.p Q).map_add (jetFlowLocalEncode a) (jetFlowLocalEncode b))
    change JetKernel.localize D.shell.p s (jetFlowLocalDecode (jetFlowLocalEncode a + jetFlowLocalEncode b)) =
      (JetKernel.localize D.shell.p s (jetFlowLocalDecode (jetFlowLocalEncode a))).add
        (JetKernel.localize D.shell.p s (jetFlowLocalDecode (jetFlowLocalEncode b))) at h
    rwa [← hEncode, hDecode, hDecode, hDecode] at h
  have hTrim := JetKernel.trim_add_of_finiteAt hj hb' hkW hp hs D.shell 0 (jetF54SamplingKernel_valid D 0)
  refine ⟨sourceRGSampledSourceFreeInput D g HJ J 0, sourceRGSampledSourceFreeInput D g HB B 0,
    ?_, hJP, hBP⟩
  simp only [sourceRGSampledSourceFreeInput_eq_add_trim, coefficientRgSampledIntegratedKernel,
    hL, hEmbed, HJ, HB, V, hTrim]
  apply JetKernel.ext_value
  funext n a y
  simp only [JetKernel.add]
  abel

private theorem localized_split_of_magnitude (p : Fin 2 → ℝ × ℝ)
    {s ρ kF kW b x : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (l : JetLocalCoefficients) (hl : (l.magnitude : ℝ) ≤ b + x) :
    let L := 6 * ρ ^ 2 + ρ ^ 4
    ∃ J B : JetKernel p,
      JetKernel.localize p s l = J.add B ∧
      J.normAt kF ρ s ≤ ENNReal.ofReal (L * b) ∧
      B.normAt kW ρ s ≤ ENNReal.ofReal (L * x) := by
  intro L
  let K := JetKernel.localize p s l
  let f : ℝ := if b + x = 0 then 0 else b / (b + x)
  let g := 1 - f
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hf : 0 ≤ f := by
    dsimp [f]
    split_ifs <;> positivity
  have hf₁ : f ≤ 1 := by
    dsimp [f]
    split_ifs with h
    · norm_num
    · exact (div_le_one (lt_of_le_of_ne (add_nonneg hb hx) (Ne.symm h))).2 (by linarith)
  have hg : 0 ≤ g := sub_nonneg.mpr hf₁
  have hfb : f * (b + x) = b := by
    dsimp [f]
    split_ifs with h
    · linarith
    · field_simp
  have hgx : g * (b + x) = x := by
    dsimp only [g]
    rw [sub_mul, one_mul, hfb]
    ring
  refine ⟨K.smul (f : ℂ), K.smul (g : ℂ), ?_, ?_, ?_⟩
  · apply JetKernel.ext_value
    funext n a y
    simp only [JetKernel.add, JetKernel.smul, g, Complex.ofReal_sub, Complex.ofReal_one]
    change K.value n a y = _
    ring
  · rw [JetKernel.smul_normAt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
    have hNorm := (JetKernel.localize_normAt_le p kF ρ s hs l).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl hL))
    refine (mul_le_mul_right hNorm (ENNReal.ofReal f)).trans_eq ?_
    have hProd : f * (L * (b+x)) = L*b := calc
      f * (L * (b + x)) = L * (f * (b + x)) := by ring
      _ = _ := by rw [hfb]
    rw [← ENNReal.ofReal_mul hf, hProd]
  · rw [JetKernel.smul_normAt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
    have hNorm := (JetKernel.localize_normAt_le p kW ρ s hs l).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl hL))
    refine (mul_le_mul_right hNorm (ENNReal.ofReal g)).trans_eq ?_
    have hProd : g * (L * (b+x)) = L*x := calc
      g * (L * (b + x)) = L * (g * (b + x)) := by ring
      _ = _ := by rw [hgx]
    rw [← ENNReal.ofReal_mul hg, hProd]

/-- The actual positive-depth preparation preserves the two spatial
weights. The fixed trim constant depends only on the fixed outgoing
exponent. The localized coefficients use their supplied fixed and cold
magnitude bounds in their already converted units. -/
theorem physicalT3_positivePreparation_split_of_twoWeights :
    ∃ κCap > (0 : ℝ),
    ∀ κFixed : ℝ, 0 < κFixed → κFixed ≤ κCap →
    ∃ MFixed > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κFixed →
    ∃ MWorking > (0 : ℝ),
    ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (ρ b x bLocal xLocal : ℝ)
      (hρ : 0 < ρ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hbLocal : 0 ≤ bLocal) (hxLocal : 0 ≤ xLocal),
    let s := infraredScale D.shell (j+1)
    let L := 6 * ρ ^ 2 + ρ ^ 4
    ∀ (J B : JetKernel D.shell.p) (l : JetLocalCoefficients),
      J.normAt (Real.sqrt 2 * κFixed) ρ s ≤ ENNReal.ofReal b →
      B.normAt (Real.sqrt 2 * κ) ρ s ≤ ENNReal.ofReal x →
      (l.magnitude : ℝ) ≤ bLocal + xLocal →
      ∃ J' B' : JetKernel D.shell.p,
        (JetKernel.localize D.shell.p s l).add
          (@JetKernel.trim (jetF54SamplingKernel D) _ (J.add B) D.shell (j+1)) = J'.add B' ∧
        J'.normAt κFixed ρ s ≤ ENNReal.ofReal (L * bLocal + MFixed * b) ∧
        B'.normAt κ ρ s ≤ ENNReal.ofReal (L * xLocal + MWorking * x) := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨S, κCap, hS, hCap, hTrim⟩ := JetKernel.trim_normAt_le
  have hM (M₁ M₂ : ℝ) (hM₁ : 1 ≤ M₁) (_ : 1 ≤ M₂) :
      0 < 6 * S * max M₁ M₂ :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hS))
      (zero_lt_one.trans_le (hM₁.trans (le_max_left _ _)))
  refine ⟨κCap, hCap, ?_⟩
  intro κFixed hFixed hFixedCap
  obtain ⟨F₁, F₂, hF₁, hF₂, hTrimF⟩ := hTrim κFixed hFixed hFixedCap
  let MF := 6 * S * max F₁ F₂
  refine ⟨MF, hM F₁ F₂ hF₁ hF₂, ?_⟩
  intro κ hκ hle
  obtain ⟨W₁, W₂, hW₁, hW₂, hTrimW⟩ := hTrim κ hκ (hle.trans hFixedCap)
  let MW := 6 * S * max W₁ W₂
  refine ⟨MW, hM W₁ W₂ hW₁ hW₂, ?_⟩
  intro D j ρ b x bLocal xLocal hρ hb hx hbLocal hxLocal s L J B l hJ hB hl
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hJF := ((J.normAt_le_of_spatialWeight_le hs.le
      (mul_le_mul_of_nonneg_left hle hsqrt.le)).trans hJ).trans_lt ENNReal.ofReal_lt_top
  have hBF := hB.trans_lt ENNReal.ofReal_lt_top
  have hAdd := JetKernel.trim_add_of_finiteAt hJF hBF (mul_pos hsqrt hκ) hρ hs D.shell (j+1)
    (jetF54SamplingKernel_valid D (j+1))
  obtain ⟨JL, BL, hL, hJL, hBL⟩ :=
    localized_split_of_magnitude D.shell.p (ρ := ρ) (kF := κFixed) (kW := κ)
      hs hbLocal hxLocal l hl
  let T (K : JetKernel D.shell.p) := K.trim D.shell (j+1)
  have hF := hTrimF D.shell j (coefficientRgReferenceSampler_valid D (j+1)) ρ D.shell.p J
  rw [coefficientRgReferenceSampler_trim D J (j+1), J.pretrimNorm_eq_normAt_sqrt_two,
    ← infraredScale_succ] at hF
  have hW := hTrimW D.shell j (coefficientRgReferenceSampler_valid D (j+1)) ρ D.shell.p B
  rw [coefficientRgReferenceSampler_trim D B (j+1), B.pretrimNorm_eq_normAt_sqrt_two,
    ← infraredScale_succ] at hW
  have hTF : (T J).normAt κFixed ρ s ≤ ENNReal.ofReal (MF * b) := by
    rw [ENNReal.ofReal_mul (hM F₁ F₂ hF₁ hF₂).le]
    exact hF.trans (mul_le_mul_right hJ _)
  have hTW : (T B).normAt κ ρ s ≤ ENNReal.ofReal (MW * x) := by
    rw [ENNReal.ofReal_mul (hM W₁ W₂ hW₁ hW₂).le]
    exact hW.trans (mul_le_mul_right hB _)
  have hL₀ : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨JL.add (T J), BL.add (T B), ?_, ?_, ?_⟩
  · rw [hL, hAdd]
    apply JetKernel.ext_value
    funext n a y
    simp only [JetKernel.add, T]
    abel
  · rw [ENNReal.ofReal_add (mul_nonneg hL₀ hbLocal) (mul_nonneg (hM F₁ F₂ hF₁ hF₂).le hb)]
    exact (JL.add_normAt_le _ _ _ _ hs.le).trans (add_le_add hJL hTF)
  · rw [ENNReal.ofReal_add (mul_nonneg hL₀ hxLocal) (mul_nonneg (hM W₁ W₂ hW₁ hW₂).le hx)]
    exact (BL.add_normAt_le _ _ _ _ hs.le).trans (add_le_add hBL hTW)

/-- Apply the positive-depth estimate to the actual sampled input
on the same history, using the split of its untrimmed output. -/
theorem physicalT3_positiveSampledPreparation_split_of_twoWeights :
    ∃ κCap > (0 : ℝ),
    ∀ κFixed : ℝ, 0 < κFixed → κFixed ≤ κCap →
    ∃ MFixed > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κFixed →
    ∃ MWorking > (0 : ℝ),
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
      (ρ b x bLocal xLocal : ℝ)
      (hρ : 0 < ρ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hbLocal : 0 ≤ bLocal) (hxLocal : 0 ≤ xLocal),
    let s := infraredScale D.shell (j+1)
    let L := 6 * ρ ^ 2 + ρ ^ 4
    ∀ (J B : JetKernel D.shell.p),
      coefficientRgSampledIntegratedKernel D g H V (j+1) = J.add B →
      J.normAt (Real.sqrt 2 * κFixed) ρ s ≤ ENNReal.ofReal b →
      B.normAt (Real.sqrt 2 * κ) ρ s ≤ ENNReal.ofReal x →
      ((H.localCoefficients (j+1)).magnitude : ℝ) ≤ bLocal + xLocal →
      ∃ J' B' : JetKernel D.shell.p,
        sourceRGSampledSourceFreeInput D g H V (j+1) = J'.add B' ∧
        J'.normAt κFixed ρ s ≤ ENNReal.ofReal (L * bLocal + MFixed * b) ∧
        B'.normAt κ ρ s ≤ ENNReal.ofReal (L * xLocal + MWorking * x) := by
  obtain ⟨cap, hcap, hPrep⟩ := physicalT3_positivePreparation_split_of_twoWeights
  refine ⟨cap, hcap, ?_⟩
  intro kF hkF hkFCap
  obtain ⟨MF, hMF, hPrep⟩ := hPrep kF hkF hkFCap
  refine ⟨MF, hMF, ?_⟩
  intro kW hkW hkWF
  obtain ⟨MW, hMW, hPrep⟩ := hPrep kW hkW hkWF
  refine ⟨MW, hMW, ?_⟩
  intro D g H V j ρ b x bLocal xLocal hρ hb hx hbLocal hxLocal s L J B hSplit hJ hB hl
  rw [sourceRGSampledSourceFreeInput_eq_add_trim, hSplit]
  exact hPrep D j ρ b x bLocal xLocal hρ hb hx hbLocal hxLocal J B _ hJ hB hl

/-- The split of the actual sampled input propagates through the same
normalized contraction, with the full prescribed history used for both
components. The divisor is applied by the contraction once. -/
theorem physicalT3_sampledOutput_split_of_twoWeights
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V J B : JetKernel D.shell.p) (j : ℕ)
    {κ κFixed ρ c₁ cΓ b x : ℝ} (hκ : κ ≤ κFixed) (hκ₀ : 0 ≤ κ) (hρ : 0 < ρ)
    (hDiv : ‖H.normalization j - 1‖ ≤ 1/96)
    (hReserve : (2 * ‖H.normalization j‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hSmall : (c₁/cΓ)*(b+x) ≤ 1)
    (hIn : sourceRGSampledSourceFreeInput D g H V j = J.add B) :
    let s := infraredScale D.shell j
    let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
    JetKernelTreeShellControl (sourceRGShellPairing D (g j)) κFixed s c₁ cΓ →
    J.normAt κFixed ρ s ≤ ENNReal.ofReal b →
    B.normAt κ ρ s ≤ ENNReal.ofReal x →
    ∃ J' B' : JetKernel D.shell.p,
      coefficientRgSampledIntegratedKernel D g H V (j+1) = J'.add B' ∧
      J'.normAt κFixed ρ (infraredScale D.shell (j+1)) ≤ ENNReal.ofReal ((6+C)*b) ∧
      B'.normAt κ ρ (infraredScale D.shell (j+1)) ≤ ENNReal.ofReal ((8+C)*x) := by
  intro s C hP hJ hB
  rw [coefficientRgSampledIntegratedKernel_succ, hIn, infraredScale_succ]
  exact shellIntegration_split_of_twoWeights (fun i => sourceRGShellPairing D (g i))
    j J B hκ hP hκ₀ hρ (H.normalization j) hDiv hReserve hb hx hJ hB hSmall

/-- The actual local prescription and its kinetic subtraction retain
the two budgets once the raw output and reference ratio are controlled.
The same divisor converts the quadratic and quartic entries. -/
theorem physicalT3_generatedLocalBudget_of_twoWeights
    (κFixed : ℝ) (hFixed : 0 < κFixed) :
    ∃ CFixed > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κFixed →
    ∃ CWorking > (0 : ℝ),
    ∀ (A : AdaptedInfraredCutoffData) (V J B : JetKernel A.shell.p) (j : ℕ)
      (ρ b x zF zW M : ℝ) (hρ : 1 ≤ ρ) (hb : 0 ≤ b) (hx : 0 ≤ x)
      (hzF : 0 ≤ zF) (hzW : 0 ≤ zW) (hM : 0 ≤ M),
    let s := infraredScale A.shell (j+1)
    PhysicalT2BulkHistory.raw A V j = J.add B →
    J.normAt κFixed ρ s ≤ ENNReal.ofReal b →
    B.normAt κ ρ s ≤ ENNReal.ofReal x →
    (∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ M) →
    ‖KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1‖ ≤ zF + zW →
    1/2 ≤ ‖PhysicalT2BulkHistory.divisor A V j‖ →
    ((PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1)).magnitude ≤
      4 * (CFixed * b * ρ⁻¹ ^ 2 + zF * M) + 4 * (CWorking * x * ρ⁻¹ ^ 2 + zW * M) := by
  obtain ⟨CF, hCF, hRead⟩ := physicalT3_localReadout_norm_of_twoWeights κFixed hFixed
  refine ⟨CF, hCF, ?_⟩
  intro κ hk hle
  obtain ⟨CW, hCW, hRead⟩ := hRead κ hk hle
  refine ⟨CW, hCW, ?_⟩
  intro A V J B j ρ b x zF zW M hρ hb hx hzF hzW hM s hRaw hJ hB hUnit hZ hDiv
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have hBound := hRead A.shell.p J B ρ s b x hρ hs hb hx hJ hB
  rw [← hRaw] at hBound
  refine (physicalT3_prescribedLocals_succ_le A V j (by positivity) (add_nonneg hzF hzW)
    hM hUnit hBound hZ hDiv).trans_eq ?_
  ring

/-- The fixed and cold input budgets pay the same convergence condition
on the native and sampled actions. The fixed budget is bounded by half
the smallness allowance independently of the working exponent. -/
theorem physicalT3_sampledActions_of_twoWeightBudgets
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (J : ℕ)
    {κ κFixed ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hκF : κ ≤ κFixed) (hρ : 0 < ρ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let N := PhysicalT2BulkHistory.normalized A V
    let s := infraredScale D.shell
    (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ j < J, SourceRGShellBounds D j κ c₁ cΓ (g j)) →
    (∀ j ≤ J, (N j).FiniteAt κ ρ (s j) ∧
      (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt κ ρ (s j)) →
    (∀ j < J, ∃ b x : ℝ, 0 ≤ b ∧ 0 ≤ x ∧ b ≤ cΓ / (2*c₁) ∧ x ≤ cΓ / (2*c₁) ∧
      ∀ K : JetKernel D.shell.p,
        K = PhysicalT2BulkHistory.input A V j ∨ K = sourceRGSampledSourceFreeInput D g H V j →
        ∃ B X : JetKernel D.shell.p, K = B.add X ∧
          B.normAt κFixed ρ (s j) ≤ ENNReal.ofReal b ∧ X.normAt κ ρ (s j) ≤ ENNReal.ofReal x) →
    ∀ j ≤ J, Quotient.mk (sourceRGActionSetoid D j) (N j) =
      coefficientRgSampledIntegratedAction D g H V j := by
  intro D g H N s hReserve hShell hFinite hInputs
  apply PhysicalT2BulkHistory.sampledAction_of_norms A V J hκ hρ hReserve hShell hFinite
  intro j hj
  obtain ⟨b, x, hb, hx, hbCap, hxCap, hK⟩ := hInputs j hj
  have hs : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hSmall : (c₁ / cΓ) * (b + x) ≤ 1 := by
    calc
      _ ≤ (c₁ / cΓ) * (cΓ / (2*c₁) + cΓ / (2*c₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add hbCap hxCap) (div_nonneg hc₁.le hcΓ.le)
      _ = 1 := by field_simp; ring
  have hNorm (K : JetKernel D.shell.p)
      (h : K = PhysicalT2BulkHistory.input A V j ∨ K = sourceRGSampledSourceFreeInput D g H V j) :
      K.normAt κ ρ (s j) ≤ ENNReal.ofReal (b + x) := by
    obtain ⟨B, X, hEq, hB, hX⟩ := hK K h
    rw [hEq, ENNReal.ofReal_add hb hx]
    exact (B.add_normAt_le X κ ρ (s j) hs).trans
      (add_le_add ((B.normAt_le_of_spatialWeight_le hs hκF).trans hB) hX)
  exact ⟨b+x, add_nonneg hb hx, hSmall, hNorm _ (Or.inl rfl), hNorm _ (Or.inr rfl)⟩

end TiltedIsing.Impl.RG.Packet3

