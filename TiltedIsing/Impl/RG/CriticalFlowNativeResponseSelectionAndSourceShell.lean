-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeResponseUniformAndSourceShell
public import TiltedIsing.Impl.RG.CriticalFlowNativeResponseUniform
public import TiltedIsing.Impl.RG.CriticalFlowNativeSampledReserve
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Common source reserves for a pressure-certified member -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal NNReal

/-- The positive-source analytic response can be prepared before the
 member is chosen. The common scale cap and degree reserve
precede the member and the marked input constants. The source disc and
cold threshold then precede temperature, slope, weight and enumeration.
The output uses the actual compensated trajectory of the causal match
(Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.1 [`sec:bulk-sources`]; Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem analyticResponse_of_pressureMemberCapsAndSourceShell
    (support rate : ℝ) (hSupport : 0 < support) (hRate : 0 < rate) :
    ∃ cap degreeMin : ℝ, 0 < cap ∧ 0 < degreeMin ∧
    ∀ (s : {v : ℝ // 0 < v}) (ε : ConditionalRGDegreeParameter),
      s.val ≤ cap → degreeMin ≤ ε.val⁻¹ →
    ∀ (a : {v : ℝ // 0 < v}) (σ : ℝ≥0) (Bmax : ℝ≥0∞) (C Y : ℝ),
      rate * Real.sqrt s.val ≤ a.val → 0 < σ → Bmax < ⊤ → 0 < C → 0 ≤ Y →
    ∃ Cr > 0, ∃ R : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < R E) ∧
    ∃ d₀ > 0,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d)
      {κ ρ r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
      T.support = support → T.scale = s → T.degree = ε → T.spatialWeight = a →
      0 ≤ r → 0 ≤ d → d ≤ d₀ → M.dBeta ≤ d →
      ‖T.parameter.val‖ ≤ Y * d →
      T.history = M.flow.history → T.normalization.Z = M.referenceNormalization →
      M.UniformBounds C r →
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ Bmax →
      ∃ B : HmsosCanonicalAnalyticBulkResponse, B.C = Cr ∧ B.s₀ = s.val / 2 ∧
        (∀ E, (B.sourceFunctional E).radius = R E) ∧
        (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
        (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) ∧
        (∀ E (A : CoefficientRgFiniteSource E), ‖A‖ < R E →
          (B.sourceFunctional E).limit A = T.sourceLimit A) ∧
        T.SourceShellSummabilityByEdgeSet := by
  obtain ⟨capU, κU, Ui, Ug, Up, hcapU, hκU, hUi, hUg, hUp, hOuter⟩ :=
    outerPairingCaps_of_supportBound support hSupport
  obtain ⟨capS, η, κS, Ci, Cg, Cp, hcapS, hη, hκS, hCi, hCg, hCp, hRunning⟩ :=
    runningShellCaps_of_supportBound support hSupport
  obtain ⟨κCalc, hκCalc, hCalc⟩ := packetFive_sampledCalculus_of_degreeReserve
  obtain ⟨κTrim, hκTrim, hTrim⟩ := packetFive_initialTrim_of_strongEndpoint
  let κ := min (min (κU / 4) κS) (min (κCalc / 2) (min (κTrim / 2) (rate / 16)))
  have hκ : 0 < κ := lt_min (lt_min (by positivity) hκS)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hκU' : 4 * κ ≤ κU := by
    linarith only [show κ ≤ κU / 4 from (min_le_left ..).trans (min_le_left ..)]
  have hκS' : κ ≤ κS := (min_le_left ..).trans (min_le_right ..)
  have hκCalc' : 2 * κ ≤ κCalc := by
    linarith only [show κ ≤ κCalc / 2 from (min_le_right ..).trans (min_le_left ..)]
  have hκTrim' : 2 * κ ≤ κTrim := by
    linarith only [show κ ≤ κTrim / 2 from ((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)]
  have hκRate : 16 * κ ≤ rate := by
    linarith only [show κ ≤ rate / 16 from ((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)]
  let ρMin := 128 * (Real.sqrt Cg + Real.sqrt Ug + 1)
  have hρMin : 0 < ρMin := by dsimp only [ρMin]; positivity
  obtain ⟨J, hJκ, hJi, hJg, hJρ, hJ⟩ :=
    hCalc ⟨2 * κ, by positivity⟩ hκCalc' Ci Cg ρMin hCi hCg hρMin.le
  change J.κ = 2 * κ at hJκ
  let ρ := J.ρ
  have hρ : 0 < ρ := hρMin.trans_le hJρ
  have hτ : Real.sqrt Cg / ρ ≤ 1 / 128 := (div_le_iff₀ hρ).mpr (by
    dsimp only [ρMin] at hJρ
    linarith only [hJρ, Real.sqrt_nonneg Ug])
  have hτU : Real.sqrt Ug / ρ ≤ 1 / 128 := (div_le_iff₀ hρ).mpr (by
    dsimp only [ρMin] at hJρ
    linarith only [hJρ, Real.sqrt_nonneg Cg])
  obtain ⟨Ktrim, hKtrim, hTrim⟩ := hTrim (2 * κ) (by positivity) hκTrim'
  let L := 32 * (Real.sqrt Ug + ρ + 1)
  have hL : 0 < L := by dsimp only [L]; positivity
  let cap := min (min capU capS) (min 1 (L⁻¹ ^ 2))
  have hcap : 0 < cap := lt_min (lt_min hcapU hcapS)
    (lt_min one_pos (pow_pos (inv_pos.mpr hL) 2))
  refine ⟨cap, 2 * ρ, hcap, by positivity, ?_⟩
  intro s ε hs hDegree a σ Bmax C Y ha hσ hBmax hC hY
  let c : {v : ℝ // 0 < v} := ⟨16 / ε.val, by positivity [ε.property.1]⟩
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith only [ε.property.2])
  have hs₁ : s.val ≤ 1 := hs.trans ((min_le_right ..).trans (min_le_left ..))
  have hRoot : Real.sqrt s.val ≤ L⁻¹ := by
    apply (Real.sqrt_le_left (inv_nonneg.mpr hL.le)).2
    exact hs.trans ((min_le_right ..).trans (min_le_right ..))
  have hFermion : 2 * ρ * Real.sqrt s.val / min 1 c.val < 1 := by
    rw [min_eq_left hc, div_one]
    have hh := mul_le_mul_of_nonneg_left hRoot (show 0 ≤ 2 * ρ by positivity)
    have hq : (2 * ρ) * L⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hL]
      dsimp only [L]
      linarith only [Real.sqrt_nonneg Ug, hρ]
    exact hh.trans_lt hq
  have hUFermion : 16 * Real.sqrt (Ug * s.val) / min 1 c.val ≤ 1 / 2 := by
    rw [min_eq_left hc, div_one, Real.sqrt_mul hUg.le]
    calc
      _ = (16 * Real.sqrt Ug) * Real.sqrt s.val := by ring
      _ ≤ (16 * Real.sqrt Ug) * L⁻¹ := mul_le_mul_of_nonneg_left hRoot (by positivity)
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hL]
        dsimp only [L]
        linarith only [hρ]
  let x₀ := 1 / (4 * (max (Up / Ug) (Ui / Ug) + 1))
  let u := 1 / (32 * (Ci / Cg + 1))
  have hx₀ : 0 < x₀ := by dsimp only [x₀]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  have hUSmall : max (Up / Ug) (Ui / Ug) * x₀ ≤ 1 / 4 := by
    rw [mul_comm]
    dsimp only [x₀]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  have hSmall : (Ci / Cg) * u ≤ 1 / 32 := by
    rw [mul_comm]
    dsimp only [u]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  obtain ⟨Cr, hCr, R, hR, hResponse⟩ :=
    physicalPacketFive_nativeResponse_of_outer_and_sampledCapsAndSourceShell s hs₁ c σ hσ Bmax hBmax
      hκ hρ hCi hCg hCp hUi hUg hUp hx₀ hu.le hSmall hτ hτU hUSmall hUFermion hFermion
  let m := a.val / 2
  have hm : 0 < m := half_pos a.property
  let A := 16 * (1 + 4 / m^2 + 24 / m^4) * (s.val^2)⁻¹ +
    (6 * (2 * ρ)^2 + (2 * ρ)^4) * Y
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let K := (6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt Ug / (2 * ρ))^2) * A
  have hK : 0 ≤ K := by dsimp only [K]; positivity [jetKernelOneStepSelfConstant_nonneg]
  obtain ⟨dCap, hdCap, hCap⟩ := sampledInputCap_of_coldMatch J hJ hC
    (mul_nonneg hKtrim.le hK) hu
  let d₀ := min (min 1 dCap) (min (x₀ / (2 * (A + 1)))
    (min (Ug / (Ui * (A + 1))) (min η (1 / 96) / (C + 1))))
  have hd₀ : 0 < d₀ := lt_min (lt_min one_pos hdCap) (lt_min (by positivity)
    (lt_min (by positivity) (div_pos (lt_min hη (by norm_num)) (by positivity))))
  refine ⟨Cr, hCr, R, hR, d₀, hd₀, ?_⟩
  intro F β x y hb hx w d T κM ρM r M hSupportT hsT hεT haT hr hd hdCold hdMatch hy hHist hZ hBounds hMarked
  have hcT : T.fieldWeight = c := by
    apply Subtype.ext
    change 16 / T.degree.val = 16 / ε.val
    rw [hεT]
  have hsU : T.scale.val ≤ capU := by rw [hsT]; exact hs.trans ((min_le_left ..).trans (min_le_left ..))
  have hsS : T.scale.val ≤ capS := by rw [hsT]; exact hs.trans ((min_le_left ..).trans (min_le_right ..))
  have hd₁ : d ≤ 1 := hdCold.trans ((min_le_left ..).trans (min_le_left ..))
  have hScalarBound : C * M.dBeta^2 ≤ min η (1 / 96) := by
    have h := (le_div_iff₀' (by positivity : 0 < C + 1)).mp
      (hdCold.trans (((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)))
    have hsq := (pow_le_pow_left₀ M.dBeta_pos.le hdMatch 2).trans
      (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)] : d^2 ≤ d)
    exact (mul_le_mul_of_nonneg_left hsq hC.le).trans (by nlinarith only [h, hd])
  have hSpace : 8 * κ * Real.sqrt s.val + m ≤ a.val := by
    have hh := mul_le_mul_of_nonneg_right hκRate (Real.sqrt_nonneg s.val)
    dsimp only [m]
    linarith only [hh, ha]
  have hU := hOuter T hSupportT hsU
  have hS := hRunning T hSupportT hsS
    (fun j => (T.scalar_cap_of_matched M hZ hBounds j).trans (hScalarBound.trans (min_le_left ..)))
  have hOuterAt (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ κU) :
      let sU := infraredScale T.outer.shell 0
      let gU := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
      Nonempty (JetKernelTreeShellControl gU k sU Ui Ug) ∧
      ∀ l b : JetLeg × Pt, ‖gU.value l b‖ * jetKernelOneStepLineWeight k sU (l.2 - b.2) ≤
        Up * sU ^ (1 + (l.1.2.order + b.1.2.order)) := by
    exact ⟨⟨(Classical.choice hU.1).shrinkSpatialExponent hk hk'⟩, fun l b =>
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg _)))
        (norm_nonneg _)).trans (hU.2 l b)⟩
  have hRunningAt (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 2 * κS) (j : ℕ) :
      SourceRGShellBounds T.native j k Ci Cg (T.shells j) ∧
      ∀ l b : JetLeg × Pt, ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight k (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)) := by
    obtain ⟨⟨⟨hSupp, ⟨G⟩⟩, hSmooth⟩, hPoint⟩ := hS true j
    exact ⟨⟨⟨hSupp, ⟨G.shrinkSpatialExponent hk hk'⟩⟩, hSmooth⟩, fun l b =>
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg _)))
        (norm_nonneg _)).trans (hPoint l b)⟩
  have hStrongOuter : T.outerInput.normAt (4 * κ) (2 * ρ) (infraredScale T.outer.shell 0) ≤
      ENNReal.ofReal (A * d) := by
    have hDegreeT : 2 * ρ ≤ T.degree.val⁻¹ := by rwa [hεT]
    have hScaleT : T.scale.val ≤ 1 := by rwa [hsT]
    have hSpaceT : 2 * (4 * κ) * Real.sqrt T.scale.val + m ≤ T.spatialWeight.val := by
      rw [hsT, haT]
      linarith only [hSpace]
    have h := T.outerInput_norm_le_of_markedZero ⟨4 * κ, by positivity⟩ hm
      (by positivity) hDegreeT hd hScaleT hSpaceT hy
    rw [hsT] at h
    exact h
  have hColdOuter : A * d ≤ x₀ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).mp
      (hdCold.trans ((min_le_right ..).trans (min_le_left ..)))
    nlinarith only [h, hd]
  have hColdUV : (Ui / Ug) * (A * d) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < Ui * (A + 1))).mp
      (hdCold.trans (((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)))
    rw [div_mul_eq_mul_div, div_le_iff₀ hUg, one_mul]
    nlinarith only [h, mul_nonneg hUi.le hd]
  have hStrongNative := T.compensated_norm_le_of_outerCold
    (Classical.choice (hOuterAt (4 * κ) (by positivity) hκU').1)
    (show 0 < 2 * ρ by positivity)
    ((div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hρ (by linarith only [hρ])).trans hτU)
    hA hd hColdUV hStrongOuter
  have hInitialTrim := hTrim T.native T.compensated ρ (K * d) hρ (mul_nonneg hK hd) (by
    rw [show 2 * (2 * κ) = 4 * κ by ring]
    exact hStrongNative)
  have hTrimAt :
      (@JetKernel.trim (jetF54SamplingKernel T.native) _ T.compensated T.native.shell 0).normAt
        J.κ J.ρ (infraredScale T.native.shell 0) ≤ ENNReal.ofReal (Ktrim * K * d) := by
    rw [hJκ, mul_assoc]
    exact hInitialTrim
  have hRunAt (j : ℕ) : SourceRGShellBounds T.native j J.κ J.c₁ J.cΓ (T.shells j) := by
    rw [hJκ, hJi]
    exact (hRunningAt (2 * κ) (by positivity) (by linarith only [hκS']) j).1.gram_mono hJg
  have hOrd := hCap T M hr hd (hdCold.trans ((min_le_left ..).trans (min_le_right ..))) hdMatch
    hHist hZ hBounds hTrimAt hRunAt
  refine hResponse T hsT hcT ?_ hMarked ?_ ?_ ?_ ?_ ?_
  · rw [haT]
    have h := mul_nonneg (show 0 ≤ 6 * κ by positivity) (Real.sqrt_nonneg s.val)
    linarith only [hSpace, h, hm]
  · have hsU' : 0 ≤ infraredScale T.outer.shell 0 := by rw [T.outerScale_zero_eq]; exact T.scale.property.le
    exact ((T.outerInput.normAt_le_of_spatialWeight_le (ρ := ρ) hsU' (by linarith only [hκ])).trans
      (T.outerInput.normAt_le_of_degreeWeight_le hsU' hρ.le (by linarith only [hρ]))).trans
      (hStrongOuter.trans (ENNReal.ofReal_le_ofReal hColdOuter))
  · intro b
    exact hOuterAt _ (by cases b <;> simp <;> positivity)
      (by cases b <;> simp <;> linarith only [hκ, hκU'])
  · intro b j
    have h := hRunningAt (if b then 2 * κ else κ)
      (by cases b <;> simp <;> positivity)
      (by cases b <;> simp <;> linarith only [hκ, hκS']) j
    exact ⟨h.1.1.2, h.2⟩
  · intro j
    exact (T.prescription_caps_of_matched M hHist hZ hC.le hr hBounds j).1.trans
      (hScalarBound.trans (min_le_right ..))
  · intro j
    rw [← hJκ]
    exact hOrd j

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
