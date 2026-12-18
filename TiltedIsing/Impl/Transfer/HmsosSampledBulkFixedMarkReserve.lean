-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledBulkPointwiseTaylor
import all TiltedIsing.Impl.Transfer.HmsosSampledBulkPointwiseTaylor
public import TiltedIsing.Impl.Transfer.HmsosSampledBulkOrdinaryBudget
public import TiltedIsing.Impl.Transfer.HmsosCanonicalBulkSourceSummands
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumSeries
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairVacuum
import all TiltedIsing.Impl.Transfer.HmsosCanonicalBulkSourceSummands
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Planar fixed-mark reserves for the finite sampled comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter Dimers
open scoped ENNReal NNReal Topology

/-- The common planar degree weight, packed disc and fixed-tuple mass.
A finite receiving degree can use a factor at most `4 / 5` of this
weight, leaving a reserve for the degrees omitted by the finite grid
(the proof of Theorem 5.34 [`thm:bulk-source-functional`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
structure HmsosSampledFixedMarkReserve where
  κ : {x : ℝ // 0 < x}
  ρ : {x : ℝ // 0 < x}
  B : {x : ℝ // 0 < x}
  R : {x : ℝ // 0 < x}
  dmax : {x : ℝ // 0 < x}
  radius : Finset CoefficientRgEdge → NNReal
  radius_pos : ∀ E, 0 < radius E
  packed : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R.val / 2
  growth : {x : ℝ // 0 < x}
  growth_le : growth.val ≤ (2 : ℝ) ^ (1 / 4 : ℝ)
  degree_reserve : 2 * ρ.val * Real.sqrt dmax.val < 1

/-- Analytic and complete-degree inputs to the finite planar reference
row at the same compensated sampled member. -/
@[expose] def HmsosSampledFixedMarkReserve.At [LinearOrder FieldOccurrence]
    (A : HmsosSampledFixedMarkReserve) (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ) : Prop :=
  D.shell.dStar.val ≤ A.dmax.val ∧
  (∀ j (E : Finset CoefficientRgEdge) n a x, ∃ p,
    HasFPowerSeriesOnBall (𝕜 := ℂ) (fun z : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V
        (coefficientRgFirstStepSourceField kernel D.shell.p) j z n a x) p 0 (A.radius E)) ∧
  ∀ j {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
    let f := sourceRGFixedMarkWordRow D shells H V kernel j A.κ.val A.ρ.val e
    Summable f ∧ (∑' z, f z) * A.R.val ^ m ≤ A.growth.val ^ j * A.B.val

/-- Retain the packed planar mass alongside the uniform pointwise bound of every sampled
infrared vacuum shell on the selected, compensated HMSOS member.
The constants and support radius precede the temperature, slope
and weight. The ordinary and marked first-step estimates are
used at the same flow (Lemma 5.33 [`lem:source-shell-summability`]; the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem hmsosSampledBulkPointwiseTaylorWithFixedMark_of_pressureMargin_and_initialTrim
    [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ w : U, p ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32)
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (Cpoint : ℝ) (hCpoint : 0 < Cpoint)
    (hs₁ : MP.s₀.val ≤ 1)
    (hDegree : 2 * C.ρ * Real.sqrt MP.s₀.val < 1) :
    ∃ (C₀ c : ℝ) (r : Finset CoefficientRgEdge → ℝ) (A : HmsosSampledFixedMarkReserve),
      0 < C₀ ∧ 0 < c ∧ (∀ E, 0 < r E) ∧ (∀ E, r E ≤ (A.radius E : ℝ)) ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.slice β).betaRange) ξ (hξ : ξ ∈ (F.slice β).parameterRange)
          (w : U) (y : DressedSourceParameter MP.s₀.val MP.bStar)
          (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
          (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (D : AdaptedInfraredCutoffData)
          (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ),
        let Kf := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
        let O' := O.toProduction
        let g := O'.normalizedShells
        let V := O'.initialInteraction
        let H := O'.prescribedHistory
        infraredScale D.shell 0 = MP.s₀.val →
        O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ w.val.toLiquidHoneycombWeights →
        (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
          C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * O'.dBeta) →
        (∀ j (l m : JetLeg × (ℤ × ℤ)),
          ‖(sourceRGPairing D g j).value l m‖ *
            jetKernelOneStepLineWeight C.κ (infraredScale D.shell j) (l.2 - m.2) ≤
            Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order))) →
        let kernel := movingFirstStepBulkKernel Q Kf L M S.sites y
        let G₀ (j : ℕ) (E : Finset CoefficientRgEdge) := sourceRGSourceOnlyScaleTerm D g H V (F := E)
          (coefficientRgFirstStepSourceField kernel D.shell.p) j
        (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G₀ j E) p 0 (ENNReal.ofReal (r E))) ∧
        (∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G₀ j) e‖ ≤
          C₀ ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
            Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
        (∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G₀ j) e‖ ≤
          C₀ ^ 2 * ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
            ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
            Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))) ∧
        A.At D g H V kernel := by
  let Kf (w : U) := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
  have hInputs := hmsosSampledFirstStepSpatialUniformInputs_of_pressureMargin S MP hs hb hp hfloor hcost
  obtain ⟨a, σ, B, hσ, hB, hMarked⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity Kf F hInputs
  let Bhist := max 1 MP.C
  obtain ⟨K, ηOrd, hK, hηOrd, _, hOrdinary⟩ :=
    sampledBulkOrdinaryBudget_of_causal_and_initialTrim C hcalc Bhist MP.rDecay
      (le_max_left _ _) MP.rDecay_pos
  let κ := min C.κ (a.val / Real.sqrt MP.s₀.val) / 2
  let spatial (b : Bool) := if b then 2 * κ else κ
  have hκ : 0 < κ := div_pos
    (lt_min C.κ_pos (div_pos a.property (Real.sqrt_pos.mpr MP.s₀.property))) (by norm_num)
  have hSpatial (b : Bool) : 0 < spatial b := by cases b <;> dsimp [spatial] <;> positivity
  have hSpatialUpper (b : Bool) : spatial b ≤ min C.κ (a.val / Real.sqrt MP.s₀.val) := by
    have he : 2 * κ = min C.κ (a.val / Real.sqrt MP.s₀.val) := by unfold κ; ring
    cases b
    · exact (le_mul_of_one_le_left hκ.le (by norm_num : (1 : ℝ) ≤ 2)).trans_eq he
    · exact he.le
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hσ' : 0 < (σ : ℝ) := hσ
  let q := C.c₁ / C.cΓ
  have hq : 0 < q := div_pos C.c₁_pos C.cΓ_pos
  let θ := (Cpoint / C.c₁) * MP.s₀.val
  have hθ : 0 < θ := mul_pos (div_pos hCpoint C.c₁_pos) MP.s₀.property
  let η : ℝ := 1 / 160
  let U₀ := η / q
  let B₀ := η / (q * θ)
  have hU₀ : 0 < U₀ := by unfold U₀ η; positivity
  have hB₀ : 0 < B₀ := by unfold B₀ η; positivity
  let d := 2 * C.ρ * Real.sqrt MP.s₀.val
  have hd : d < 1 := hDegree
  let A := (4 * B.toReal / MP.s₀.val) * (d ^ 2 / (1 - d))
  have hA : 0 ≤ A := by unfold A; positivity [sub_pos.mpr hd, MP.s₀.property]
  let t := min (1 / 2) (B₀ / (2 * (A + 1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1 / 2 := min_le_left _ _
  have htB : t ≤ B₀ / (2 * (A + 1)) := min_le_right _ _
  let R := (σ : ℝ) * t
  have hR : 0 < R := mul_pos hσ' ht
  have hRσ : R < σ := mul_lt_of_lt_one_right hσ' (ht₁.trans_lt (by norm_num))
  let radius (E : Finset CoefficientRgEdge) : NNReal :=
    ⟨R / ((E.card : ℝ) + 1), by positivity⟩
  have hradius (E : Finset CoefficientRgEdge) : 0 < radius E := by
    apply NNReal.coe_pos.mp
    change 0 < R / ((E.card : ℝ) + 1)
    positivity
  have hdiv (E : Finset CoefficientRgEdge) : (radius E : ℝ) ≤ R :=
    div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) E.card])
  have hrσ (E : Finset CoefficientRgEdge) : radius E ≤ σ := by exact_mod_cast (hdiv E).trans hRσ.le
  have hPack (E : Finset CoefficientRgEdge) : (E.card : ℝ) * (radius E : ℝ) ≤ R := by
    change (E.card : ℝ) * (R / ((E.card : ℝ) + 1)) ≤ R
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < (E.card : ℝ) + 1 by positivity)).mpr
    nlinarith only [hR.le]
  let C₀ := 4 * max 1 (Cpoint / C.cΓ) * max 1 (4 * (MP.s₀.val * B₀)) * R⁻¹
  let c := κ / Real.sqrt 2
  let packed (E : Finset CoefficientRgEdge) : NNReal := radius E / 2
  have hPacked (E : Finset CoefficientRgEdge) : 0 < packed E :=
    div_pos (hradius E) (by norm_num)
  let r₀ (E : Finset CoefficientRgEdge) := min (radius E : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1)))
  let r (E : Finset CoefficientRgEdge) := min (r₀ E) (packed E : ℝ)
  have hC₀ : 0 < C₀ := mul_pos
    (mul_pos (mul_pos (by norm_num) (one_pos.trans_le (le_max_left _ _)))
      (one_pos.trans_le (le_max_left _ _))) (inv_pos.mpr hR)
  let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hdecay : 0 < decay := Real.rpow_pos_of_pos (by norm_num) _
  let ratio := q / 2 * U₀
  let J := MP.s₀.val * B₀ / R
  let Bpair := max (C₀ ^ 2) (max (MP.s₀.val * B₀ / R ^ 2)
    ((Cpoint / C.c₁) * ((q / 2) / (1 - ratio)) / 2 * J ^ 2))
  have hBpair : 0 ≤ Bpair := (sq_nonneg C₀).trans (le_max_left _ _)
  let pairBudget := 8 * (Bpair + Bpair / decay) + Bpair
  have hPairBudget : 0 ≤ pairBudget := by unfold pairBudget; positivity
  let Cbulk := max C₀ (Real.sqrt pairBudget)
  have hCbulk : 0 < Cbulk := hC₀.trans_le (le_max_left _ _)
  have hPackedBudget (E : Finset CoefficientRgEdge) :
      (E.card : ℝ) * (packed E : ℝ) ≤ R / 2 := by
    change (E.card : ℝ) * ((radius E : ℝ) / 2) ≤ R / 2
    calc
      _ = ((E.card : ℝ) * (radius E : ℝ)) / 2 := (mul_div_assoc _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (hPack E) (by norm_num : (0 : ℝ) ≤ 2)
  let reserve : HmsosSampledFixedMarkReserve :=
    ⟨⟨κ, hκ⟩, ⟨C.ρ, hρ⟩, ⟨B₀, hB₀⟩, ⟨R, hR⟩, MP.s₀, packed, hPacked, hPackedBudget,
      ⟨7 / 6, by norm_num⟩, fixedMarkGrowth_le, hDegree⟩
  have hr₀ (E : Finset CoefficientRgEdge) : 0 < r₀ E :=
    lt_min (by exact_mod_cast hradius E) (by positivity)
  have hr (E : Finset CoefficientRgEdge) : 0 < r E :=
    lt_min (hr₀ E) (by exact_mod_cast hPacked E)
  refine ⟨Cbulk, c, r, reserve, hCbulk, div_pos hκ (by positivity), hr, fun E => min_le_right _ _, ?_⟩
  let δ₀ := min ηOrd (min (U₀ / K) (min 1 (1 / (100 * Bhist))))
  have hBhist : 0 < Bhist := one_pos.trans_le (le_max_left _ _)
  have hδ₀ : 0 < δ₀ := lt_min hηOrd (lt_min (div_pos hU₀ hK) (lt_min one_pos (by positivity)))
  have hRate := firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  filter_upwards [hMarked, hRate.eventually (gt_mem_nhds hδ₀)] with β hβMarked hβSmall
  intro hβ ξ hξ w y L M Q D O Kf' O' g V H hScale hMember hShell hTrim hPoint kernel G₀
  have hMember' := (O.isMatchedFlowMember_toProduction_iff MP (F.slice β) β hβ ξ hξ
    w.val.toLiquidHoneycombWeights).mpr hMember
  obtain ⟨hβO, _, hCd, hcd, _, _, _, hUniform, _, hCausal, _, _, _, _⟩ := hMember'
  have hδ : O'.dBeta ≤ δ₀ := by
    rw [O'.dBeta_eq, hβO, hCd, hcd]
    exact hβSmall.le
  have hδ' := hδ.trans (min_le_right _ _)
  have hδ₁ : O'.dBeta ≤ 1 := (hδ'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδB := mul_le_mul_of_nonneg_right (show MP.C ≤ Bhist from le_max_right _ _) O'.dBeta_pos.le
  have hHist : O'.UniformBounds Bhist MP.rDecay :=
    ⟨hUniform.1.trans hδB, fun j => (hUniform.2.1 j).trans
      (mul_le_mul_of_nonneg_right hδB (by positivity)), hUniform.2.2.1.trans hδB,
      fun j => (hUniform.2.2.2 j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  let control (b : Bool) (j : ℕ) := (Classical.choice (hShell j).1.2).shrinkSpatialExponent
    (hSpatial b).le ((hSpatialUpper b).trans (min_le_left _ _))
  have hP (b : Bool) (j : ℕ) (l m : JetLeg × (ℤ × ℤ)) :
      ‖(sourceRGPairing D g j).value l m‖ *
        jetKernelOneStepLineWeight (spatial b) (infraredScale D.shell j) (l.2 - m.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order)) :=
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((hSpatialUpper b).trans (min_le_left _ _)) (Real.sqrt_nonneg _))) (norm_nonneg _)).trans
      (hPoint j l m)
  have hOrd (j : ℕ) :=
    hOrdinary O' hCausal hHist (hδ.trans (min_le_left _ _)) hShell hTrim j
  have hOrd' (b : Bool) (j : ℕ) :
      let J := sourceRGSourceFreeInput D g H V j
      J.FiniteAt (spatial b) C.ρ (infraredScale D.shell j) ∧
        (J.normAt (spatial b) C.ρ (infraredScale D.shell j)).toReal ≤ U₀ ∧
        q * (J.normAt (spatial b) C.ρ (infraredScale D.shell j)).toReal ≤ 1 / 4 := by
    intro J
    have hs := (control b j).scale_pos
    have hNorm := J.normAt_le_of_spatialWeight_le (s := infraredScale D.shell j) (ρ := C.ρ) hs.le ((hSpatialUpper b).trans (min_le_left _ _))
    have ht := ENNReal.toReal_mono (hOrd j).1.ne hNorm
    have hk : K * O'.dBeta ≤ U₀ := by
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp (hδ'.trans (min_le_left _ _))
    exact ⟨hNorm.trans_lt (hOrd j).1, ht.trans ((hOrd j).2.1.trans hk),
      (mul_le_mul_of_nonneg_left ht hq.le).trans (hOrd j).2.2⟩
  have hζ (j : ℕ) : (99 / 100 : ℝ) ≤ ‖H.normalization j‖ := by
    have hnorm := O'.hasCausalNormalization_of_flowIsCausal hCausal hHist
    have hz : ‖H.normalization j - 1‖ ≤ Bhist * O'.dBeta ^ 2 := by
      rw [O'.prescribedNormalization_eq_of_flowIsCausal hCausal, add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs, ← hnorm.ratio_eq_scalarJet j]
      exact hHist.2.2.2 j
    have hSmallβ : O'.dBeta ≤ 1 / (100 * Bhist) :=
      ((hδ'.trans (min_le_right _ _)).trans (min_le_right _ _))
    have hd := (le_div_iff₀ (show 0 < 100 * Bhist by positivity)).mp hSmallβ
    have hsq : O'.dBeta ^ 2 ≤ O'.dBeta := by
      nlinarith only [mul_nonneg O'.dBeta_pos.le (sub_nonneg.mpr hδ₁)]
    have hzLe := hz.trans (mul_le_mul_of_nonneg_left hsq hBhist.le)
    have ht := norm_sub_norm_le (1 : ℂ) (H.normalization j)
    rw [norm_one, norm_sub_rev] at ht
    linarith
  have hθ' : (C.c₁ / C.cΓ) / 2 *
      (U₀ + ((Cpoint / C.c₁) * infraredScale D.shell 0) * B₀) ≤ η := by
    rw [hScale]
    change q / 2 * (U₀ + θ * B₀) ≤ η
    unfold U₀ B₀
    field_simp [hq.ne', hθ.ne']
    nlinarith
  have hMarked' : firstBulkSourceMarkedNorm kernel a ⟨1, one_pos⟩ σ ≤ B :=
    hβMarked hβ ξ hξ Q w y L M S.sites
  have hInit : (4 * (firstBulkSourceMarkedNorm kernel a ⟨1, one_pos⟩ σ).toReal / MP.s₀.val) *
      (d ^ 2 / (1 - d)) * (t / (1 - t)) ≤ B₀ := by
    have hcoef : (4 * (firstBulkSourceMarkedNorm kernel a ⟨1, one_pos⟩ σ).toReal / MP.s₀.val) *
        (d ^ 2 / (1 - d)) ≤ A :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB.ne hMarked') (by norm_num)) MP.s₀.property.le)
        (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hd.le))
    have ht' : t / (1 - t) ≤ 2 * t := (div_le_iff₀ (by linarith)).mpr (by
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)])
    have ht₀ : 0 ≤ t / (1 - t) :=
      div_nonneg ht.le (sub_nonneg.mpr (ht₁.trans (by norm_num)))
    refine (mul_le_mul hcoef ht' ht₀ hA).trans ?_
    have h := (le_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).mp htB
    nlinarith only [h, ht.le]
  have hFlow (b : Bool) := sourceRGSourceFieldDifference_allScales_of_markedNorm_and_countedBudgets
    Q Kf' L M S.sites y D g H V hρ hCpoint (control b) (hP b) a ⟨1, one_pos⟩ σ hσ hR hRσ radius hradius hPack hrσ
    hB₀.le (by norm_num : (0 : ℝ) ≤ 23 / 20) (by norm_num : (0 : ℝ) ≤ 7 / 6)
    (by norm_num : (7 / 6 : ℝ) ≤ 2) (by norm_num [η]) (by norm_num [η])
    (hMarked'.trans_lt hB)
    (by rw [hScale]; exact (le_div_iff₀ (Real.sqrt_pos.mpr MP.s₀.property)).mp ((hSpatialUpper b).trans (min_le_right _ _)))
    (hScale.symm ▸ hs₁)
    (by simpa only [hScale, min_self, div_one] using hd)
    (by
      rw [hScale]
      simp only [min_self, div_one]
      have htR : R / (σ : ℝ) = t := by unfold R; field_simp
      rw [htR]
      exact hInit)
    hθ' (hOrd' b) (fun j => fixedMarkNormalizationReserve C (hζ j))
  have hDegreeΓ : 16 * Real.sqrt C.cΓ ≤ C.ρ := by
    have h : (16 * Real.sqrt C.cΓ) / C.ρ ≤ 1 := by
      rw [mul_div_assoc]
      linarith only [C.gram_reserve]
    simpa only [one_mul] using (div_le_iff₀ hρ).mp h
  have hVac := sourceRGSourceOnlyScaleTerm_series_and_pointwise_of_fixedMarkField Q Kf' L M S.sites y
    D g H V hκ hρ hCpoint.le (control false) (hP false) hDegreeΓ hR hB₀.le (by norm_num) fixedMarkGrowth_le radius hradius
    (fun j => ⟨(hOrd' false j).1, (hOrd' false j).2.2⟩)
    (fun j => (hFlow false j).1) (fun j => (hFlow false j).2.1)
  let s := infraredScale D.shell
  have hAnalytic (j : ℕ) (E : Finset CoefficientRgEdge) (n : ℕ)
      (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A n α x) 0 := by
    obtain ⟨p, hp⟩ := (hFlow false j).1 E n α x
    exact hp.analyticAt
  have hDamp (j : ℕ) : s j * (7 / 6 : ℝ) ^ j ≤ MP.s₀.val * decay ^ j := by
    have he : (2 : ℝ) ^ (1 / 4 : ℝ) / 2 = decay := by
      unfold decay
      rw [show -(3 / 4 : ℝ) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
    have hq' : (7 / 6 : ℝ) / 2 ≤ decay :=
      (div_le_div_of_nonneg_right fixedMarkGrowth_le (by norm_num)).trans_eq he
    calc
      _ = MP.s₀.val * ((7 / 6 : ℝ) / 2) ^ j := by
        rw [← hScale]
        simp only [s, infraredScale, pow_zero, div_one, div_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq' _) MP.s₀.property.le
  have hWord (b : Bool) (j : ℕ) {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :
      let T := coefficientRgSourceTupleSupport e
      let eT (i : Fin m) : T := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let word := sourceRGFixedMarkWordRow D g H V kernel j (spatial b) C.ρ eT
      Summable word ∧ s j * (∑' z, word z) ≤ MP.s₀.val * B₀ * decay ^ j * R⁻¹ ^ m := by
    intro T eT word
    have h := (hFlow b j).2.1 hm T eT
    have hmass := (le_div_iff₀ (pow_pos hR m)).mpr h.2
    refine ⟨h.1, (mul_le_mul_of_nonneg_left hmass ((control b j).scale_pos.le)).trans ?_⟩
    rw [div_eq_mul_inv, ← inv_pow]
    calc
      _ = (s j * (7 / 6 : ℝ) ^ j) * B₀ * R⁻¹ ^ m := by ring
      _ ≤ ((MP.s₀.val * decay ^ j) * B₀) * R⁻¹ ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDamp j) hB₀.le) (by positivity)
      _ = _ := by ring
  have hRatio : ratio = 1 / 320 := by unfold ratio U₀ η; field_simp [hq.ne']; norm_num
  have hJ : 0 ≤ J := div_nonneg (mul_nonneg MP.s₀.property.le hB₀.le) hR.le
  obtain ⟨X, hX, hXperm, hXzero, hXstep, hXmass⟩ := sourceRGTwoSourceFieldBudget_of_countedTaylor
    Q Kf' L M S.sites y D g H V hκ.le hρ hCpoint.le hU₀.le hdecay hBpair hJ
    control hP (fun b j => ⟨(hOrd' b j).1, (hOrd' b j).2.1⟩)
    (fun j => by
      obtain ⟨hζ₀, hSelf, hBranch, hLin⟩ := fixedMarkNormalizationReserve C (hζ j)
      refine ⟨norm_ne_zero_iff.mp (by linarith), hSelf, hBranch, ?_⟩
      change (_ + ratio / (1 - ratio)) / 2 ≤ decay
      refine le_trans (b := (7 / 6 : ℝ) / 2) ?_ ?_
      · rw [hRatio]
        linarith only [hLin]
      · have he : (2 : ℝ) ^ (1 / 4 : ℝ) / 2 = decay := by
          unfold decay
          rw [show -(3 / 4 : ℝ) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
        exact (div_le_div_of_nonneg_right fixedMarkGrowth_le (by norm_num)).trans_eq he)
    hAnalytic (fun b j _ hm e => (hWord b j hm e).1) (fun j => (hFlow false j).2.2)
    (fun e => (hWord true 0 (by decide) e).2.trans (by
      calc
        _ = MP.s₀.val * B₀ / R ^ 2 := by rw [pow_zero, mul_one, inv_pow, div_eq_mul_inv]
        _ ≤ Bpair := (le_max_left _ _).trans (le_max_right _ _)))
    (fun j e => (hWord true j (by decide) e).2.trans_eq (by unfold J; ring))
    (by change ratio < 1; rw [hRatio]; norm_num)
    ((le_max_right _ _).trans (le_max_right _ _) :
      (Cpoint / C.c₁) * ((q / 2) / (1 - ratio)) / 2 * J ^ 2 ≤ Bpair)
  have hMerger := sourceRGTwoSourceVacuumReadout_allScales_of_fieldBudget
    Q Kf' L M S.sites y D g H V hρ hCpoint.le (mul_nonneg MP.s₀.property.le hB₀.le)
    (inv_nonneg.mpr hR.le) hBpair (control false) (hP false) hDegreeΓ
    (fun j => ⟨(hOrd' false j).1, (hOrd' false j).2.2⟩) hAnalytic (hWord false)
    (fun j E e => hVac.2.2.2.2.1 j E 2 e)
    (show C₀ ^ 2 ≤ Bpair by exact le_max_left _ _) X hX hXperm
    (fun e => (hXzero e).le) (fun e j => (hXstep e j).le) hXmass
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j E
    have hSeries : ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G₀ j E) p 0 (ENNReal.ofReal (r₀ E)) := by
      simpa only [r₀, C₀, hScale] using hVac.2.2.2.1 j E
    obtain ⟨p, hp⟩ := hSeries
    exact ⟨p, hp.mono (ENNReal.ofReal_pos.mpr (hr E)) (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  · intro j m e
    have h : ‖coefficientRgSourceTupleReadout (G₀ j) e‖ ≤ C₀ ^ m *
        (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e)) := by
      simpa only [C₀, c, hScale] using hVac.2.2.2.2.2 j m e
    have hp : C₀ ^ m ≤ Cbulk ^ m := pow_le_pow_left₀ hC₀.le (le_max_left _ _) m
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity))
  · intro j e
    have hp : pairBudget ≤ Cbulk ^ 2 := by
      rw [← Real.sq_sqrt hPairBudget]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    let row (k : ℕ) := decay ^ (j - k) * decay ^ (2 * k) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))
    have h : ‖coefficientRgSourceTupleReadout (G₀ j) e‖ ≤ pairBudget * ∑ k ∈ Finset.range (j + 1), row k := by
      simpa only [pairBudget, row, decay, c, neg_mul, show spatial false = κ from rfl] using hMerger j e
    have hsum : 0 ≤ ∑ k ∈ Finset.range (j + 1), row k :=
      Finset.sum_nonneg fun k _ => mul_nonneg
        (mul_nonneg (pow_nonneg hdecay.le _) (pow_nonneg hdecay.le _)) (Real.exp_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right hp hsum)

  · refine ⟨?_, ?_, fun j m hm E e => (hFlow false j).2.1 hm E e⟩
    · simpa only [infraredScale, pow_zero, div_one] using hScale.le
    · intro j E n a x
      obtain ⟨p, hp⟩ := (hFlow false j).1 E n a x
      have hle : packed E ≤ radius E := div_le_self (hradius E).le (by norm_num : (1 : NNReal) ≤ 2)
      exact ⟨p, hp.mono (by exact_mod_cast hPacked E) (by exact_mod_cast hle)⟩

end TiltedIsing.Impl.Transfer
