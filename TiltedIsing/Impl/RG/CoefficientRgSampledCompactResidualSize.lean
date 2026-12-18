-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledCompactCurvature
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgComplexInitialEndpoint
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightQuadraticBeta
import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import TiltedIsing.Impl.RG.JetKernelMemoryConstant
import Mathlib.Tactic

/-! # Compact-uniform weighted size of the sampled complex residual -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Dimers

private theorem sampledCompact_historyDecay_ge_curvatureRatio : (2 / 3 : ℝ) ≤ criticalHistoryDecay := by
  have h : criticalHistoryDecay = (1 / 2 : ℝ) ^ (8 : ℝ)⁻¹ := by
    unfold criticalHistoryDecay criticalHistoryExponent
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h, Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 8)]
  norm_num [← Real.rpow_natCast]

private theorem sampledCompact_historyLocal_magnitude_le
    (H : SourceCriticalComplexHistory) {e : ℝ} (hH : H.InDomain e) (k : ℕ) :
    ((⟨fun w => (H.q k).1 w / 2, (H.q k).2, H.lambda k⟩ : JetLocalCoefficients).magnitude : ℝ) ≤ e := by
  have hw : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
    (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
  have hq : ‖H.q k‖ ≤ e :=
    (le_mul_of_one_le_left (norm_nonneg _) hw).trans (hH.1 k)
  apply (jetFlowLocalDecode_magnitude_le_norm
    ((fun w => (H.q k).1 w / 2), (H.q k).2, H.lambda k)).trans
  change max ‖fun w => (H.q k).1 w / 2‖ (max ‖(H.q k).2‖ ‖H.lambda k‖) ≤ e
  refine max_le ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hq)).mpr (fun w => ?_))
    (max_le ((le_max_right _ _).trans hq) (hH.2 k))
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans
    ((norm_le_pi_norm _ w).trans ((le_max_left _ _).trans hq))

/-- The complex ordinary-minus-reference beta has a common weighted size
on the compact physical adapter. The calculus, cutoff ceiling and
activity radius precede the weight and chart parameter. The comparison
uses the trim of the same compensated endpoint and the signed reference
readout (§5.4.2 [`sec:critical-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgSampledCompactNonreferenceBeta_size_of_supportBound
    (support : ℝ) (hSupport : 0 < support) (κmax : {u : ℝ // 0 < u}) :
    ∃ (K : JetFlowConstants) (S r C a B E : ℝ), 0 < S ∧ 0 < r ∧ 0 < C ∧
      0 < a ∧ 0 < B ∧ 0 < E ∧ K.κ ≤ κmax.val ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ support → F.s₀.val ≤ S →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          E * D.shell.dStar.val ≤ 1 / 8 ∧
          (∀ k w q, q ∈ adaptedInfraredMomentumAnnulus D k →
            ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
              E * infraredScale D.shell k ^ 2) ∧
          (∀ l : ℕ → ℂ, ∀ e : ℝ, 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j, ‖criticalComplexScalarHistory D l j‖ ≤ B * e ^ 2) ∧
          (∀ z : ℕ → ℂ, (∀ k, ‖z k‖ ≤ a) → ∀ j, ∀ ref : Bool,
            SourceRGShellBounds D j K.κ K.c₁ K.cΓ (criticalComplexShells D z ref j)) ∧
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (e δ : ℝ),
            0 ≤ e → e ≤ r → 0 ≤ δ → δ ≤ K.ε₀ → H.InDomain e →
            (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
              K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
            CoefficientRgComplexReferenceSlopeAt D H →
            ∀ j, ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
              C * (δ + e ^ 2 + e * D.shell.dStar.val) * criticalHistoryDecay ^ j := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨_, _, a₀, S₀, κ₀, c₁, cΓ, _, r₀, B, E, _, _, ha₀, hS₀, hκ₀, hc₁, hcΓ,
    _, hr₀, hB, hE, hcharts⟩ :=
    coefficientRgSampledCompactComplexShells_of_supportBound support hSupport
  obtain ⟨S₁, r₁, C₁, hS₁, hr₁, hC₁, hcurvature⟩ :=
    coefficientRgSampledCompactCurvatureMarks_of_supportBound support hSupport
  obtain ⟨κ₁, hκ₁, hchoose⟩ := jetFlow_choose_calculus_constants
  let κ := min κ₀ (min κ₁ κmax.val)
  obtain ⟨K, hκ, hc, hG, hK⟩ := hchoose
    ⟨κ, lt_min hκ₀ (lt_min hκ₁ κmax.property)⟩
    ((min_le_right _ _).trans (min_le_left _ _)) c₁ cΓ hc₁ hcΓ
  let d₀ := min a₀ K.ε₀
  let r := min (min r₀ r₁) (min d₀ B⁻¹)
  have hd₀ : 0 < d₀ := lt_min ha₀ K.epsilon_pos
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) (lt_min hd₀ (inv_pos.mpr hB))
  let A := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let b := criticalHistoryDecay
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hAb : A < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [criticalHistoryExponent] : -(3 / 4 : ℝ) < -criticalHistoryExponent)
  have hdA : jetFlowDecay ≤ A := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hd : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  let Kq := K.CL * K.ρ⁻¹ ^ 2 * 4 * (K.c₁ / K.cΓ) * (K.CLoc + K.C₁ * K.CLoc ^ 2 * K.ε₀) * K.CLoc
  let M := max C₁ (max K.calculusMemoryConstant Kq)
  have hM : 0 < M := hC₁.trans_le (le_max_left _ _)
  let C := 2 * M + (2 * M) * (1 + 1) * (1 - A / b)⁻¹ + (4 * B) * 1
  have hgap : 0 < 1 - A / b := sub_pos.mpr ((div_lt_one hb).mpr hAb)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨K, min S₀ S₁, min r 1, C, a₀, B, E, lt_min hS₀ hS₁, lt_min hr one_pos,
    hC, ha₀, hB, hE, ?_, hK, ?_⟩
  · rw [hκ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  intro w F hw hF hFcut y D hchart
  obtain ⟨_, _, hsmall, hTaylor, hscalar, hshell⟩ := hcharts w F hw hF
    (hFcut.trans (min_le_left _ _)) y D hchart
  have hS (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ ≤ a₀) (j : ℕ) (ref : Bool) :
      SourceRGShellBounds D j K.κ K.c₁ K.cΓ (criticalComplexShells D z ref j) := by
    have h : SourceRGShellBounds D j κ₀ c₁ cΓ (criticalComplexShells D z ref j) := by
      cases ref
      · exact (hshell z hz j).1
      · exact (hshell z hz j).2.1
    obtain ⟨⟨hsupp, ⟨T⟩⟩, hsm⟩ := h
    rw [hc, hG]
    exact ⟨⟨hsupp, coefficientRgReferenceTreeControl_of_smallerWeight T K.κ_pos.le
      (by rw [hκ]; exact min_le_left _ _)⟩, hsm⟩
  refine ⟨hsmall, hTaylor, fun l e he her => hscalar l e he
    (her.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))), hS, ?_⟩
  intro V H e δ he her hδ hδK hH hV hSlope
  have he_r := her.trans (min_le_left _ _)
  have heC : e ≤ K.ε₀ :=
    (he_r.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (min_le_right _ _)
  let z := criticalComplexScalarHistory D H.lambda
  have hz0 i : ‖z i‖ ≤ B * e ^ 2 :=
    hscalar H.lambda e he (he_r.trans ((min_le_left _ _).trans (min_le_left _ _))) hH.2 i
  have hz i : ‖z i‖ ≤ e := by
    have heB : e ≤ B⁻¹ := he_r.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hBe : e * B ≤ 1 := (le_div_iff₀ hB).mp (by simpa only [one_div] using heB)
    exact (hz0 i).trans (by nlinarith [mul_le_mul_of_nonneg_right hBe he])
  have hzA i : ‖z i‖ ≤ a₀ := (hz i).trans
    (he_r.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hOrd i := (hS z hzA i false).1.2.some
  have hq k : ‖H.q k‖ ≤ 1 * e * b ^ k := by
    change _ ≤ 1 * e * criticalHistoryDecay ^ k
    rw [one_mul, criticalHistoryDecay_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (criticalFlowHistoryWeight_positive k)).mpr (by
      simpa only [mul_comm] using hH.1 k)
  have hqsmall k : ‖H.q k‖ ≤ e := by
    have hwt : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
      (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
    exact (le_mul_of_one_le_left (norm_nonneg _) hwt).trans (hH.1 k)
  have hRef := CoefficientRgComplexReferenceReadoutAt.of_referenceSlope hSlope
  let d k := D.shell.dStar.val * (2 / 3 : ℝ) ^ k
  have hd' k : d k ≤ D.shell.dStar.val * b ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) sampledCompact_historyDecay_ge_curvatureRatio k)
      D.shell.dStar.property.le
  apply criticalBeta_complexBound_of_comparison (sourceCriticalComplexNonreferenceBeta D V H)
    (fun k => ‖H.q k‖) d A b 1 e δ D.shell.dStar.val (2 * M) (4 * B)
    hA hb hAb (by norm_num) he (her.trans (min_le_right _ _)) hδ D.shell.dStar.property.le
    (by positivity) (by positivity) hq hd'
  intro j
  apply sourceCriticalComplexNonreferenceBeta_le_of_shellMarks D V H j A e δ M (4 * B) d
    ((hz _).trans (heC.trans (K.epsilon_le.trans ((min_le_left _ _).trans (by norm_num)))))
    (by nlinarith only [hz0 (j + 1)]) (hRef.reference_mass j) (hRef.reference_slope j)
  · have hh := coefficientRgComplexInitialEndpoint_le_of_sampledBounds K hK D V H z j
      hδ hδK hV (fun k _ => (sampledCompact_historyLocal_magnitude_le H hH k).trans heC)
      (fun k _ => (hz k).trans heC) (fun k _ => hOrd k)
    rw [mul_assoc] at hh
    have hMem : K.calculusMemoryConstant ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    exact hh.trans (mul_le_mul hMem
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdA j) hδ)
      (by positivity) hM.le)
  · have hh := coefficientRgComplexQuadraticEndpoint_le_of_sampledBounds K hK D H z j e he heC
      (fun k _ => hqsmall k) (fun k _ => hH.2 k) (fun k _ => hz k) (fun k _ => hOrd k)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) he)
      (Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hA _) (norm_nonneg _))))
  · intro k hk t ht
    obtain ⟨v, hv, hvb⟩ := hcurvature w F hw hF (hFcut.trans (min_le_right _ _)) y D hchart
      H.lambda e he (he_r.trans ((min_le_left _ _).trans (min_le_right _ _))) hH.2 j k hk t ht
    have hd₀k : 0 ≤ d k := mul_nonneg D.shell.dStar.property.le (pow_nonneg (by norm_num) _)
    have hvb' : ‖v‖ ≤ C₁ * e * (jetFlowDecay ^ (j - k) * d k) := by
      simpa only [d, hchart.1] using hvb
    refine ⟨v, hv, hvb'.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hdA (j - k)) hd₀k)
      (mul_nonneg (pow_nonneg hd _) hd₀k) (mul_nonneg hM.le he)

end TiltedIsing.Impl.RG
