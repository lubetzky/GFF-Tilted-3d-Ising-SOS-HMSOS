-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3HistoryBounds
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MemberCertification
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import Mathlib.Tactic

/-! # Rate bounds for the selected C3 history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- At the selected history, the endpoint and coordinate rates imply the
membership history inequalities. The scalar estimate is evaluated on the
activity interval of that same history. -/
theorem physicalPacketFive_c3SelectedHistoryInputs_of_rateBounds
    (MP : CoefficientRgMatchedFlowParameters) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (t d L : ℝ) (x : SourceCriticalCoordinates)
    (hd : 0 < d) (hL : 0 < L) (hρ : d ≤ MP.ρ) (hρε : MP.ρ ≤ MP.ε)
    (hx : ‖x‖ ≤ d) (ht : |t| ≤ d)
    (hSmall : (1 + criticalFlowHistoryDecayConstant) * d ≤ MP.ε)
    (hC : 3 + criticalFlowHistoryDecayConstant ≤ MP.C)
    (hCL : L * (1 + criticalFlowHistoryDecayConstant) ^ 2 ≤ MP.C) :
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    SourceCriticalHistoryReal H →
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H →
    V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) =
      (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 →
    (∀ e, 0 < e → e ≤ MP.ε → (∀ j, |H.lambda j| ≤ e) → ∀ j, |R.z j| ≤ L * e ^ 2) →
    (let Dh := criticalHalfCutoff D
     let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
       R.z R.Z false
     let h := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
     ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g h V MP.κ MP.ρ j) →
    CoefficientRgSampledMatchedHistoryInputs MP D V t d d x := by
  intro H R hReal hForward hInitial hScalar hTrees
  let c := criticalFlowHistoryDecayConstant
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let e := (1 + c) * d
  have he : 0 < e := mul_pos (by dsimp [c]; positivity [hc]) hd
  have hLambda (j : ℕ) : |H.lambda j| ≤ e := by
    change |criticalHistoryQuartic t x.2.2 j| ≤ e
    have hx' := ((norm_snd_le x.2).trans (norm_snd_le x)).trans hx
    exact (criticalHistoryQuartic_abs_le t x.2.2 j).trans
      ((add_le_add ht (mul_le_mul_of_nonneg_left hx' hc)).trans_eq (by dsimp [e]; ring))
  have hSmall' : SourceCriticalHistorySmall H MP.ε MP.ρ := by
    have h := sourceCriticalHistorySmall_of_coordinates hd.le (le_trans (le_mul_of_one_le_left hd.le (le_add_of_nonneg_right hc)) hSmall)
      (show |t| + c * d ≤ MP.ε from (add_le_add ht le_rfl).trans (by nlinarith only [hSmall]))
      x hx
    exact ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal hρ), h.2.2.1.trans hρ, hρε⟩
  have hWeight : (2 + c) * ‖x‖ + |t| ≤ MP.C * d := by
    calc
      _ ≤ (2 + c) * d + d := add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) ht
      _ = (3 + c) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hd.le
  have hInfra : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  have hWeighted : ‖x‖ ≤ d + infraredScale D.shell 0 * |t| + t ^ 2 := by
    exact hx.trans ((le_add_of_nonneg_right (mul_nonneg hInfra (abs_nonneg t))).trans
      (le_add_of_nonneg_right (sq_nonneg t)))
  let A := L * (1 + c) ^ 2
  have hA : 0 < A := mul_pos hL (sq_pos_of_pos (by positivity))
  refine ⟨hReal, hForward, hInitial, hSmall', ⟨1, one_pos, by simpa only [one_mul] using hWeighted⟩,
    hWeight, ⟨A, hA, ?_⟩, hTrees⟩
  intro j
  have hj : |R.z (j + 1)| ≤ A * d ^ 2 :=
    (hScalar e he hSmall hLambda (j + 1)).trans_eq (by dsimp [A, e]; ring)
  exact le_min (hj.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le
    ((le_add_of_nonneg_right (mul_nonneg hInfra (abs_nonneg t))).trans
      ((le_add_of_nonneg_right (sq_nonneg t)).trans (le_add_of_nonneg_left (abs_nonneg t)))) 2)
    hA.le)) (hj.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg d)))

/-- The full compensation keeps the initial irrelevant trim and pays
the half-scale endpoint budget from the signed first-step norm. -/
theorem physicalPacketFive_c3CompensationBounds_of_orderedEndpoint
    (D : AdaptedInfraredCutoffData) (W : RenormalizedQuasiparticleInteraction)
    (hp : W.fermiPoint = D.shell.p)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (ρ d M : ℝ) (hρ : 0 < ρ) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (y : PhysicalChartParameter) (hy : physicalChartParameterNorm y ≤ M * d)
    (hE : conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal d) :
    let s := infraredScale D.shell 0
    let U : JetKernel D.shell.p := hp ▸ W.toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U s y
    U.FiniteAt κ.val ρ s →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0 =
      @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell 0) ∧
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤
        ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M) * d) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro s U V hU
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Q := JetKernel.localize D.shell.p s (coefficientRgCompensatingJet y)
  have hQ : Q.FiniteAt κ.val ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  refine ⟨?_, ?_⟩
  · change (U.add Q).trim D.shell 0 = _
    rw [JetKernel.trim_add_of_finiteAt hU hQ κ.property hρ hs D.shell 0
      (jetF54SamplingKernel_valid D 0), JetKernel.trim_localize]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  · have hScale : s = D.shell.dStar.val := by simp [s, infraredScale]
    have hOrdered : conditionalRGInfraredEndpointNorm ε D.shell.dStar κ
        (coefficientRgJetKernelOrdered U) ≤ ENNReal.ofReal d := by
      have hTransport {p q : Fin 2 → ℝ × ℝ} (L : JetKernel p) (he : p = q) :
          coefficientRgJetKernelOrdered (he ▸ L : JetKernel q) = coefficientRgJetKernelOrdered L := by
        subst q
        rfl
      change conditionalRGInfraredEndpointNorm ε D.shell.dStar κ
        (coefficientRgJetKernelOrdered (hp ▸ W.toJetKernel : JetKernel D.shell.p)) ≤ _
      rw [hTransport W.toJetKernel hp]
      refine (conditionalRGInfraredEndpointNorm_mono ε D.shell.dStar κ (W' := W.kernel) ?_).trans hE
      intro n a x
      by_cases hn : 2 ≤ n <;> simp [coefficientRgJetKernelOrdered, RenormalizedQuasiparticleInteraction.toJetKernel, hn]
    change conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered (coefficientRgCompensatedInitialInteraction U s y)) ≤ _
    rw [hScale]
    exact coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le ε D.shell.dStar
      (criticalHalfCutoff D).shell.dStar κ rfl U y hd hM hOrdered
      ((calc
        ‖y.1‖ = Real.sqrt (‖y.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y.1)).symm
        _ ≤ physicalChartParameterNorm y := by
          unfold physicalChartParameterNorm
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖])).trans hy)

end TiltedIsing.Impl.RG.Packet3
