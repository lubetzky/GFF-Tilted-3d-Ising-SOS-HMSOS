-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalOutput
public import TiltedIsing.Impl.RG.CriticalFlowGeometry
import all TiltedIsing.Impl.RG.CriticalFlowFixedDispersion
import all TiltedIsing.Impl.RG.CriticalFlowMovingForcing
import TiltedIsing.Impl.RG.CriticalFlowMatchedShells
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.CriticalFlowPhysicalContraction
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import all TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # Uniform bounds on the supplied native matching history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open scoped ENNReal

/-- Turn a real, linearly small sampled history and starting trim on the
supplied member into the full causal output used in the zero-source
comparison. The linear motion bound and the quadratic scalar bound
use the same cold amplitude. The tree weights and scale cap precede the
member, and the remaining constants precede temperature (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFive_causalOutput_on_member_of_history
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hsupport : 0 < support)
    (κmax : {u : ℝ // 0 < u}) :
    ∃ S κ ρ : ℝ, 0 < S ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ {s : {u : ℝ // 0 < u}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ S → b ≤ 1 →
      ∀ (a c : {u : ℝ // 0 < u}) (Cd cd Y L T E : ℝ),
        0 < Cd → 0 < cd → 0 < Y → 0 < L → 0 < T → 0 < E →
      ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧
      ∀ β : ℝ, let d := coefficientRgMovingScale Cd cd β
        d ≤ d₀ → ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let D := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∀ (V : JetKernel D.shell.p) (x : SourceCriticalCoordinates), let t :=
          (V.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re
        let H := sourceCriticalHistoryOfCoordinates t x
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
        let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
        physicalChartParameterNorm y.val ≤ Y * d →
        ‖x‖ ≤ L * d → |t| ≤ T * d →
        (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt κ ρ
          (infraredScale D.shell 0) ≤ ENNReal.ofReal (E * d) →
        V.PhysicalReal → SourceCriticalHistoryReal H →
        SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H →
        V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
          (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 →
        (∀ j, z j = (R.z j : ℂ)) →
        ∃ (ρFlow : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput D κ ρFlow),
          M.FlowIsCausal ∧ V.PhysicalReal ∧ M.initialInteraction = V ∧
          M.UniformBounds C criticalHistoryExponent ∧ M.dBeta = d := by
  obtain ⟨SG, G, hSG, hG, hGeom⟩ := physicalPacketFive_geometry_on_member W
  obtain ⟨SR, m, Kref, hSR, hm, hKref, hRef⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨eR, B, heR, hB, hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    Kref hKref hm (by norm_num : (0 : ℝ) < 1/96) le_rfl
  obtain ⟨SS, eS, κS, c₁, cΓ, hSS, heS, hκS, hc₁, hcΓ, hShell⟩ :=
    physicalPacketFour_matchedShells_of_supportBound support hsupport
  obtain ⟨κcalc, hκcalc, hChoose⟩ := @jetFlow_choose_calculus_constants coefficientRgReferenceSampler
  let k : {u : ℝ // 0 < u} :=
    ⟨min κcalc (min κS κmax.val), lt_min hκcalc (lt_min hκS κmax.property)⟩
  obtain ⟨K, hκ, h₁, hΓ, hK⟩ := hChoose k (min_le_left ..) c₁ cΓ hc₁ hcΓ
  have hκS' : K.κ ≤ κS := by rw [hκ]; exact (min_le_right ..).trans (min_le_left ..)
  have hκmax : K.κ ≤ κmax.val := by rw [hκ]; exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨r, hr, hTree⟩ := packetFour_sampledRepresentation_of_shellBounds K hK
  refine ⟨min SG (min SR SS), K.κ, K.ρ, lt_min hSG (lt_min hSR hSS), K.κ_pos, hκmax,
    K.rho_ge_one, ?_⟩
  intro s b P hs hb a c Cd cd Y L T E hCd hcd hY hL hT hE
  let A := criticalFlowHistoryDecayConstant
  have hA : 0 ≤ A := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let U := T + A * L
  let D₀ := E / (3 * K.cS)
  let J := 1 + U + L + D₀ + B * U ^ 2
  let C := 1 + G * Y + (2 + A) * L + T + B * U ^ 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity [K.cS_pos]
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let cap := min (1/4) (min eR (min eS r))
  have hcap : 0 < cap := lt_min (by norm_num) (lt_min heR (lt_min heS hr))
  let d₀ := min (cap / J) (1 / (C + 1))
  refine ⟨C, d₀, hC, lt_min (div_pos hcap hJ) (by positivity), ?_⟩
  intro β d hd₀ i y D V x t H R z hy hx ht hTrim hV hReal hForward hInit hRatio
  have hd : 0 < d := mul_pos hCd (Real.exp_pos _)
  have hJd : J * d ≤ cap := by
    rw [mul_comm J d]
    exact (le_div_iff₀ hJ).mp (hd₀.trans (min_le_left ..))
  have hJ₁ : 1 ≤ J := by
    dsimp only [J]
    linarith only [hU.le, hL.le, hD₀.le, mul_nonneg hB.le (sq_nonneg U)]
  have hQuarter : J * d ≤ 1/4 := hJd.trans (min_le_left ..)
  have hdQuarter : d ≤ 1/4 := (le_mul_of_one_le_left hd.le hJ₁).trans hQuarter
  have hd₁ : d ≤ 1 := hdQuarter.trans (by norm_num)
  have hUL : U * d ≤ cap := (mul_le_mul_of_nonneg_right
    (by dsimp [J]; linarith only [hL.le, hD₀.le, mul_nonneg hB.le (sq_nonneg U)]) hd.le).trans hJd
  have hLJ : L ≤ J := by
    dsimp [J]
    linarith only [hU.le, hD₀.le, mul_nonneg hB.le (sq_nonneg U)]
  have hDJ : D₀ ≤ J := by
    dsimp [J]
    linarith only [hU.le, hL.le, mul_nonneg hB.le (sq_nonneg U)]
  have hBJ : B * U ^ 2 ≤ J := by dsimp [J]; linarith only [hU.le, hL.le, hD₀.le]
  have hHist (e : ℝ) (hLe : L * d ≤ e)
      (hu : U * d ≤ e) : SourceCriticalHistorySmall H e (L * d) := by
    refine sourceCriticalHistorySmall_of_coordinates (mul_nonneg hL.le hd.le) hLe ?_ x hx
    calc
      _ ≤ T * d + A * (L * d) := add_le_add ht le_rfl
      _ = U * d := by dsimp [U]; ring
      _ ≤ e := hu
  have hQuartic (j : ℕ) : |H.lambda j| ≤ U * d := by
    change |criticalHistoryQuartic t x.2.2 j| ≤ U * d
    have htail := mul_le_mul_of_nonneg_left
      (((norm_snd_le x.2).trans (norm_snd_le x)).trans hx) hA
    exact (criticalHistoryQuartic_abs_le _ _ _).trans
      ((add_le_add ht htail).trans_eq (by dsimp [U]; ring))
  obtain ⟨hLinear, hRefShell⟩ := hRef W s b P
    ((hs.trans (min_le_right ..)).trans (min_le_left ..)) i y
  have hScalarBound (j : ℕ) : |R.z j| ≤ B * (U * d) ^ 2 := by
    have h := (hScalar D (fun k => (H.lambda k : ℂ)) (U * d) (mul_nonneg hU.le hd.le)
      (hUL.trans ((min_le_right ..).trans (min_le_left ..))) hLinear
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hQuartic k)
      (fun z hz k => (hRefShell (fun _ => z) k hz).1.2) j).1
    change ‖z j‖ ≤ _ at h
    rwa [hRatio j, Complex.norm_real, Real.norm_eq_abs] at h
  have hRatioBudget (j : ℕ) : |R.z j| ≤ J * d := by
    have hsq : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    calc
      _ ≤ B * (U * d) ^ 2 := hScalarBound j
      _ = (B * U ^ 2) * d ^ 2 := by ring
      _ ≤ J * d := mul_le_mul hBJ hsq (sq_nonneg _) hJ.le
  let MP : CoefficientRgMatchedFlowParameters :=
    ⟨Cd, cd, C, hCd, hcd, hC, criticalHistoryExponent, by
      unfold criticalHistoryExponent
      norm_num, s, b, K.κ, 1/4, 1/2, a, c, s⟩
  have hSmall : C * d ^ 2 < 1 := by
    have hh := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp (hd₀.trans (min_le_right ..))
    have hsq : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    have hbound := mul_le_mul_of_nonneg_left hsq hC.le
    nlinarith only [hd, hh, hbound]
  have hEpsilon : d ≤ MP.ε ^ 2 := by
    exact hdQuarter.trans (by norm_num [MP])
  have hGeometry := (hGeom P (hs.trans (min_le_left ..)) hb i y).trans
    (mul_le_mul_of_nonneg_left hy hG.le)
  have hGeometry' : _ ≤ C * d :=
    hGeometry.trans (by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hd.le
      dsimp only [C]
      linarith only [mul_nonneg (show 0 ≤ 2 + A by linarith) hL.le,
        hT.le, mul_nonneg hB.le (sq_nonneg U)])
  have hInputs : CoefficientRgSampledMatchedHistoryInputs MP D V t d d x := by
    refine ⟨hReal, hForward, hInit, ?_, ?_, ?_, ?_, ?_⟩
    · have hLd := (mul_le_mul_of_nonneg_right hLJ hd.le).trans hQuarter
      have h := hHist (1/2) (hLd.trans (by norm_num))
        ((hUL.trans (min_le_left ..)).trans (by norm_num))
      exact ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal hLd), h.2.2.1.trans hLd, by norm_num [MP]⟩
    · refine ⟨L, hL, hx.trans ?_⟩
      have hscale : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
      have hle : d ≤ d + infraredScale D.shell 0 * |t| + t ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hscale (abs_nonneg t)) |>.trans
          (le_add_of_nonneg_right (sq_nonneg t))
      exact mul_le_mul_of_nonneg_left hle hL.le
    · calc
        _ ≤ (2 + A) * (L * d) + T * d :=
          add_le_add (mul_le_mul_of_nonneg_left hx (by linarith)) ht
        _ = ((2 + A) * L + T) * d := by ring
        _ ≤ C * d := by
          apply mul_le_mul_of_nonneg_right _ hd.le
          dsimp only [C]
          linarith only [mul_nonneg hG.le hY.le, mul_nonneg hB.le (sq_nonneg U)]
    · refine ⟨B * U ^ 2, by positivity, fun j => le_min ?_ ?_⟩
      · have hscale : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
        have hle : d ≤ |t| + (d + infraredScale D.shell 0 * |t| + t ^ 2) := by
          linarith only [abs_nonneg t, mul_nonneg hscale (abs_nonneg t), sq_nonneg t]
        refine (hScalarBound (j + 1)).trans ?_
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hle 2) (by positivity)
      · refine (hScalarBound (j + 1)).trans ?_
        rw [mul_pow, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        change B * U ^ 2 ≤ C
        dsimp only [C]
        linarith only [mul_nonneg hG.le hY.le, mul_nonneg (show 0 ≤ 2 + A by linarith only [hA]) hL.le, hT.le]
    · intro Dh H' R' g A' j
      have hRun (j : ℕ) : SourceRGShellBounds D j K.κ K.c₁ K.cΓ (g j) := by
        obtain ⟨⟨hSupp, ⟨hControl⟩⟩, hSmooth⟩ :=
          hShell W s b P ((hs.trans (min_le_right ..)).trans (min_le_right ..))
            i y R.z R.z_zero (fun k => (hRatioBudget k).trans
              (hJd.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))) j
        rw [h₁, hΓ]
        exact ⟨⟨hSupp, ⟨hControl.shrinkSpatialExponent K.κ_pos.le hκS'⟩⟩, hSmooth⟩
      have hUJ : U ≤ J := by
        dsimp only [J]
        linarith only [hL.le, hD₀.le, mul_nonneg hB.le (sq_nonneg U)]
      have hLocal := packetFour_historyLocal_le H (fun k => 1 + (R.z (k + 1) : ℂ))
        (mul_nonneg hL.le hd.le)
        (hHist (J * d) (mul_le_mul_of_nonneg_right hLJ hd.le)
          (mul_le_mul_of_nonneg_right hUJ hd.le))
      have hTreeStrong : ConditionalRenormalizedTreesSampledRepresentationStatement D g A' V K.κ K.ρ j := by
        refine hTree D g A' V (J * d) (D₀ * d) (by positivity)
          (mul_le_mul_of_nonneg_right hDJ hd.le)
          (hJd.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
          ?_ hRun ?_ hLocal K.κ le_rfl j
        · have hIdentity : 3 * K.cS * (D₀ * d) = E * d := by
            dsimp [D₀]
            field_simp [K.cS_pos.ne']
          rwa [hIdentity]
        · intro k
          simpa only [A', criticalOuterHistory, sourceCriticalPrescribedHistory, add_sub_cancel_left,
            Complex.norm_real, Real.norm_eq_abs] using hRatioBudget (k + 1)
      obtain ⟨⟨terms, hTerms, hMass, hSum⟩, hBeta⟩ := hTreeStrong
      refine ⟨⟨terms, hTerms, ?_, hSum⟩, hBeta⟩
      exact (ENNReal.tsum_le_tsum (fun i => (terms i).normAt_le_of_degreeWeight_le
        (div_nonneg D.shell.dStar.property.le (by positivity)) (by norm_num : (0 : ℝ) ≤ 1/4)
        ((by norm_num : (1/4 : ℝ) ≤ 1).trans K.rho_ge_one))).trans_lt hMass
  obtain ⟨M, hCausal, hSame, hBounds, hdBeta⟩ :=
    coefficientRgSampledCausalOutput_of_historyInputs MP D i.val V x β t d hd.le hEpsilon rfl
      hSmall hGeometry' hInputs
  exact ⟨1/4, M, hCausal, hV, hSame, hBounds, hdBeta⟩

end TiltedIsing.Impl.RG.Packet3
