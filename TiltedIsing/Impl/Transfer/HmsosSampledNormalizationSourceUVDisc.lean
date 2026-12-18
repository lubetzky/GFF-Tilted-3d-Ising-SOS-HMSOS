-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationRegularSource
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletDisc
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarBudgets
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarPatchChoice
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTorusBudgets
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawFreePressure
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantUniformStop
import TiltedIsing.Impl.Transfer.LastModeSampledScalarTailEnvelope
import TiltedIsing.Impl.Transfer.WitnessMovingCompactScale

/-! # The full signed source disc at a selected first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology

/-- Combine the rooted regular fibre comparison with the exceptional
torus tail and both planar tails on the selected compact first step.
The numerical envelope of the exceptional scalar tail uses the same
covariance as the physical row. The radius and decay are common to all
weights, members, allowed tori and twists, with the
prefactor depending on the physical source support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVDisc_atFirstStep_of_externalInputs
    [LinearOrder FieldOccurrence] (F : RGAdmissible (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) :
      ∃ (c r : ℝ) (B : Finset CoefficientRgEdge → ℝ),
      0 < c ∧ 0 < r ∧ (∀ E, 0 < B E) ∧
      ∀ᶠ β in atTop,
      ∀ (hβ : β ∈ F.betaRange) (E : Finset CoefficientRgEdge), ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        (v : W) (T : RGTorusShape) (hT : T ∈ F.tori)
        (y : Fin 3 → ℂ), IsUnitTwist y →
      ∀ (z : DressedSourceParameter (S.exactZero v).s₀.val (S.exactZero v).bStar)
        (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching), N ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r / ((E.card : ℝ) + 1) →
        let w := v.val.toLiquidHoneycombWeights
        let P := (S.exactZero v).physicalSetup z
        let torus (i : HmsosSampledUVTorusTuple T E) :=
          (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
            hmsosSampledUVTupleSource i.2 0) * hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅
        let plane := hmsosMovingFirstStepSourceSummand Q (S.family v) L packing S.sites z E A ∅
        Summable (fun i => ‖torus i‖) ∧ Summable (fun i => ‖plane i‖) ∧
        ‖(∑' i, torus i) - ∑' i, plane i‖ ≤ B E * Real.exp (-c * Real.sqrt (T.scale : ℝ)) := by
  let U : CoefficientRgCompactLiquidWeightSet :=
    { weights := NormalizedLiquidWeight.toLiquidHoneycombWeights '' W
      coordinates_compact := by
        rw [Set.image_image]
        exact witnessNormalizedLiquidWeight_coordinates_compact W hW }
  let a := min F.cstar (18 * F.shapeConstant)⁻¹
  have ha : 0 < a := lt_min F.cstar_pos (by positivity [F.shapeConstant_pos])
  obtain ⟨M, hM, hfast⟩ := S.fastColumnBounds hW
  obtain ⟨dmax, hdmax, ht⟩ := hmsosSampledUVExceptionalTorus_le_of_externalInputs
    (TemperatureIndexedFamily.constant F) hparity hexistence U M a hM ha
  let d : {x : ℝ // 0 < x} := ⟨min S.constants.scale dmax, lt_min S.constants.scale_pos hdmax⟩
  have hd : d.val ≤ S.constants.scale := min_le_left _ _
  let Ct := lastModeScalarTailConstants S.constants d hd
  obtain ⟨p, hp, hpU⟩ := hmsosCanonicalFreePressure_lower U
  have hpW (v : W) : p ≤ freeDimerPressure v.val.toLiquidHoneycombWeights :=
    hpU _ ⟨v.val, v.property, rfl⟩
  obtain ⟨Lt, pack, cR, κ, η, rR, Nreg, hcR, hκ, hη, hrR, hreg⟩ :=
    hmsosSampledUVRegularDisc_atFirstStep_of_planarSummable F hexistence hparity hW S p hp hpW
  obtain ⟨cT, rT, hcT, hrT, ht⟩ := ht Ct d.val d.property
  obtain ⟨Lp, packP, cP, rP, hcP, hrP, hp⟩ :=
    hmsosSampledUVPlanarSummabilityAndTails_of_externalInputs F hexistence hparity p a hp ha S.constants
  let c := min cR (min cT cP)
  let r := min rR (min rT rP)
  let Cr (E : Finset CoefficientRgEdge) := κ * (((E.card : ℝ) / η + 2) * E.card)
  have hCr (E : Finset CoefficientRgEdge) : 0 ≤ Cr E := by dsimp only [Cr]; positivity
  have hB (E : Finset CoefficientRgEdge) : 0 < Cr E + 1 + 1 + 1 := by
    linarith only [hCr E]
  refine ⟨c, r, fun E => Cr E + 1 + 1 + 1, lt_min hcR (lt_min hcT hcP),
    lt_min hrR (lt_min hrT hrP), hB, ?_⟩
  filter_upwards [hreg, ht, hp] with β hreg ht hp
  intro hβ E
  obtain ⟨Nt, ht⟩ := ht hβ E
  obtain ⟨Np, hNp⟩ := exists_nat_ge ((2 * (E.card : ℝ) / cP) ^ 2)
  refine ⟨max (Nreg E) (max Nt Np), ?_⟩
  intro ξ hξ Q v T hT y hy z L packing hN A hA w P torus plane
  let radius := r / ((E.card : ℝ) + 1)
  have hradR : radius ≤ rR :=
    (div_le_self (le_of_lt (lt_min hrR (lt_min hrT hrP)))
      (le_add_of_nonneg_left (Nat.cast_nonneg E.card))).trans (min_le_left _ _)
  have hradT : radius ≤ rT / ((E.card : ℝ) + 1) :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
  have hradP : radius ≤ rP / ((E.card : ℝ) + 1) :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
  have hw : w ∈ U.weights := ⟨v.val, v.property, rfl⟩
  have hwp : p ≤ freeDimerPressure (S.family v).weights := by rw [S.weights_eq]; exact hpW v
  have hμ : (sourceFastSetup (S.exactZero v).toFast z).mu = kasteleynSymbol w := by
    funext q
    change (S.exactZero v).source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [S.chart_eq v, kasteleynFamilyChart] using kasteleynBareDispersion_plane w q
  have hunit (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · change ‖y 0‖ = 1
      rw [hy.1, norm_one]
    · exact hy.2.1
    · exact hy.2.2
  have hsize : (2 * (E.card : ℝ) / cP) ^ 2 ≤ (T.scale : ℝ) :=
    hNp.trans (by exact_mod_cast (le_max_right Nt Np).trans ((le_max_right _ _).trans hN))
  have hplanar X (hX : ‖X‖ ≤ radius) :=
    hp hβ ξ hξ Q (S.family v) hwp z S.sites E T hT hsize X (hX.trans hradP)
  have hpack (L' : ℕ+) (pack' : Dimers.PlaneHoneycombMatching) (X : CoefficientRgFiniteSource E) :=
    hmsosSampledUVPlanarRow_eq_of_patchChoice Q (S.family v) z Lp L'
      (packP (S.family v).weights) pack' S.sites E X
  have hregular := hreg hβ ξ hξ Q v T hT y hy z E ((le_max_left _ _).trans hN)
    radius (by dsimp only [radius]; positivity) hradR (fun X hX => by
      simpa only [← hpack Lt (pack w) X] using (hplanar X hX).1)
  have htorus X (hX : ‖X‖ ≤ radius) :=
    ht ξ hξ Q w hw le_rfl (min_le_right _ _) T hT
      ((le_max_left Nt Np).trans ((le_max_right _ _).trans hN))
      y hy.1 hunit (lastModeScalarTailFamily (S.family v) d hd) z (S.exactZero v).toFast z
      (S.covariance_eq v z) hμ ((hfast v).multiplier z) X (hX.trans hradT)
  have hdecay {c' : ℝ} (hc' : c ≤ c') :
      Real.exp (-c' * Real.sqrt (T.scale : ℝ)) ≤ Real.exp (-c * Real.sqrt (T.scale : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc') (Real.sqrt_nonneg _))
  have hslice : (TemperatureIndexedFamily.constant F).slice β = F := rfl
  have hTsum : Summable (fun i => ‖torus i‖) := by
    simpa only [torus, P, lastMode_sourceFastSetup_toExactZero, hslice]
      using (htorus A hA).1
  have hPsum : Summable (fun i => ‖plane i‖) := by
    simpa only [plane, hpack L packing A] using (hplanar A hA).1
  refine ⟨hTsum, hPsum, ?_⟩
  let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
  have hrate : 0 ≤ rate := (Real.exp_pos _).le
  obtain ⟨htr, _, hregA⟩ := hregular A hA
  obtain ⟨_, hlarge, hcollision⟩ := hplanar A hA
  have hRrate : c ≤ cR := min_le_left _ _
  have hTrate : c ≤ cT := (min_le_right _ _).trans (min_le_left _ _)
  have hPrate : c ≤ cP := (min_le_right _ _).trans (min_le_right _ _)
  let regular := hmsosSampledUVRegularTorusSet T E a
  let embedded := hmsosSampledUVEmbeddedPlanarSet T E
  let small := hmsosSampledUVSmallPlanarSet T E a
  let planeP := hmsosMovingFirstStepSourceSummand Q (S.family v) Lp
    (packP (S.family v).weights) S.sites z E A ∅
  let planeR := hmsosMovingFirstStepSourceSummand Q (S.family v) Lt (pack w) S.sites z E A ∅
  have he : plane = planeP := funext (hpack L packing A)
  have heR : planeR = planeP := funext (hpack Lt (pack w) A)
  change ‖(∑' i : regular, torus i.val) -
    ∑' i : {i : embedded // i.val ∈ small}, planeR i.val.val‖ ≤
      Cr E * Real.exp (-cR * Real.sqrt (T.scale : ℝ)) at hregA
  refine (sampledUV_sum_four_parts torus plane (hmsosSampledUVRegularTorusSet T E a)
    (hmsosSampledUVEmbeddedPlanarSet T E) (hmsosSampledUVSmallPlanarSet T E a)
    htr hPsum (R := Cr E * rate) hrate hrate hrate ?_ ?_ ?_ ?_).trans_eq ?_
  · rw [← heR.trans he.symm]
    exact hregA.trans (mul_le_mul_of_nonneg_left (hdecay hRrate) (hCr E))
  · have htail := (htorus A hA).2
    simp only [hslice, lastMode_sourceFastSetup_toExactZero] at htail
    exact htail.trans (ENNReal.ofReal_le_ofReal (hdecay hTrate))
  · rw [he]
    exact hlarge.trans (ENNReal.ofReal_le_ofReal (hdecay hPrate))
  · rw [he]
    exact hcollision.trans (ENNReal.ofReal_le_ofReal (hdecay hPrate))
  · change Cr E * rate + rate + rate + rate = (Cr E + 1 + 1 + 1) * rate
    ring

end TiltedIsing.Impl.Transfer
