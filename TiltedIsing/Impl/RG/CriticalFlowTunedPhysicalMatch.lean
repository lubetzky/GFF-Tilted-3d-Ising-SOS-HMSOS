-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedTrialContinuity
import all TiltedIsing.Impl.RG.CriticalFlowPairedHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass
import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # Matched corrected endpoints on the prescribed-zero weight curve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Weak51
open scoped ENNReal Topology

local instance packetFivePhysicalTunedMatchOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The joint chart and coefficient continuities discharge the finite-prefix
premises of the cold Brouwer solve (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_uniformTunedMatch_of_trajectoryComparison_and_endpointBudgets
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S e₀ c κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
    ∀ A : ℝ, 0 < A → ∃ M L₀ : ℝ, 0 < M ∧ 0 < L₀ ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S →
    ∀ {T : Type} [TopologicalSpace T] [FirstCountableTopology T] [LocallyCompactSpace T] [CompactSpace T] [Nonempty T]
      (w : T × DressedSourceParameter s.val b → W.weights),
    let O (v : T × DressedSourceParameter s.val b) := P.O (w v) v.2
    (∀ ν, Continuous fun v => (O v).shell.p ν) →
    (Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) => (O v.1).A v.2) →
    (Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) => (O v.1).shell.chi v.2) →
    (∀ ν, Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) =>
      linearDispersion (O v.1).shell ν v.2) →
    (∀ ν, Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) =>
      localDispersion (O v.1).shell ν v.2) →
    ∃ ε₀ > 0, ∀ τ : T,
    ∀ (e d : ℝ), 0 < e → e ≤ ε₀ → 0 < d → d ≤ 1 → A*d ≤ min (c*e) (e^2) →
    ∀ (hChart : M*d ≤ b*s.val),
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ M*d}
    let y (v : K) : DressedSourceParameter s.val b := ⟨v.val,v.property.trans hChart⟩
    let D (v : K) := physicalNativeShellChart (movingNativeChart (O (τ, y v)))
    ∀ (V : ∀ v : K, JetKernel (D v).shell.p) (B₀ : ℝ),
    let L (v : K) := (V v).localReadout (infraredScale (criticalHalfCutoff (D v)).shell 0)
    let t (v : K) := (L v).quartic.re
    let B (v : K) := sourceSampledCausalCriticalBeta (D v) (V v)
    let p (v : K) := criticalPlusQuadratic ((L v).nu, fun wi => (L v).slope wi.1 wi.2)
    (∀ n a z, Continuous (fun v => (V v).value n a z)) →
    (∀ v, (V v).normAt κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal B₀) →
    (∀ v, (V v).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0).normAt
        κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal (A*d) ∧
      |t v| ≤ A*d ∧ ‖packetFourMatchingParameter (p v) - v.val‖ ≤ A*d) →
    ∃ (v : K) (x : SourceCriticalCoordinates),
      let H := sourceCriticalHistoryOfCoordinates (t v) x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D v) H.lambda)
      let z := criticalComplexScalarHistory (D v) (fun j => (H.lambda j : ℂ))
      ‖x‖ ≤ L₀*d ∧ ‖x‖ ≤ c*e ∧ SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep (B v) H ∧
      L v = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j+1) : ℂ))).localCoefficients 0 ∧
      (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
      ∀ j, 0 < R.Z j := by
  obtain ⟨S₁,e₀,c,κ₁,ρ₁,hS₁,he₀,hc,hκ₁,hκ₁max,hρ₁,hMatch⟩ :=
    physicalPacketFive_coldTunedMatch_of_trajectoryComparison_and_trialContinuity support hsupport κmax
      hTrajectory hBrouwer
  obtain ⟨S₂,C,hS₂,hκ₂max,hCont⟩ :=
    physicalPacketFive_uniformTrialContinuity_on_weightCurve_of_initialBudgets support hsupport κmax
  let κ := max κ₁ C.κ
  let ρ := max ρ₁ C.ρ
  refine ⟨min S₁ S₂,e₀,c,κ,ρ,lt_min hS₁ hS₂,he₀,hc,hκ₁.trans_le (le_max_left _ _),
    max_le hκ₁max hκ₂max,hρ₁.trans (le_max_left _ _),?_⟩
  intro A hA
  obtain ⟨M,L₀,hM,hL₀,hMatch⟩ := hMatch A hA
  refine ⟨M,L₀,hM,hL₀,?_⟩
  intro W s b P hs T _ _ _ _ _ w O hp hMap hχ hLin hDisp
  let Y := DressedSourceParameter s.val b
  let parameterCompact : CompactSpace Y := isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  let parameterLocallyCompact : LocallyCompactSpace Y := inferInstance
  let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  let parameterNonempty : Nonempty Y := ⟨y₀⟩
  obtain ⟨r₀,hr₀,hCont⟩ := hCont W s b P (hs.trans (min_le_right _ _))
    w Prod.snd hp hMap hLin hDisp
  let N := 3*C.cS
  have hN : 0 < N := mul_pos (by norm_num) C.cS_pos
  let m := 1+c+criticalFlowHistoryDecayConstant*c+c/N
  have hDec : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hm : 0 < m := by dsimp only [m]; positivity
  refine ⟨min (min e₀ 1) (r₀/m), lt_min (lt_min he₀ one_pos) (div_pos hr₀ hm),?_⟩
  intro τ e d he hemax hd hd₁ hCold hChart K y D V B₀ L t B p hCoeff hNorm hData
  have hy : Continuous y := continuous_induced_rng.mpr continuous_subtype_val
  have hK : IsCompact (K : Set PhysicalChartParameter) := matchedBulkFlow_chartBall_isCompact _
  letI parameterCompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hScale (v : K) : (D v).shell.dStar = movingNativeScale s := congrArg movingNativeScale
    (show (O (τ, y v)).shell.dStar = s from (P.chart (w (τ, y v)) (y v)).1)
  have hScale₀ (v : K) : infraredScale (D v).shell 0 = (movingNativeScale s).val := by
    rw [infraredScale,pow_zero,div_one,hScale]
  let trim (v : K) := @JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0
  let s' (v : K) := infraredScale (D v).shell 0
  have hsp (v : K) : 0 ≤ s' v := (div_pos (D v).shell.dStar.property (by positivity)).le
  have hdegree (v : K) (U : JetKernel (D v).shell.p) :
      U.normAt C.κ C.ρ (s' v) ≤ U.normAt κ ρ (s' v) :=
    packetFour_trimNorm_le_of_weights_le U (hsp v) (le_max_right _ _)
      (zero_le_one.trans C.rho_ge_one) (le_max_right _ _)
  have hOrd (v : K) : (V v).normAt C.κ C.ρ (movingNativeScale s).val ≤ ENNReal.ofReal B₀ := by
    rw [← hScale₀ v]
    exact (hdegree v (V v)).trans (hNorm v)
  have hδ : 0 ≤ A*d := mul_nonneg hA.le hd.le
  let δ := (A*d)/N
  have hNδ : N*δ = A*d := by dsimp only [δ]; field_simp
  have hTrim (v : K) : (trim v).normAt C.κ C.ρ (s' v) ≤ ENNReal.ofReal (3*C.cS*δ) := by
    change _ ≤ ENNReal.ofReal (N*δ)
    rw [hNδ]
    exact (hdegree v (trim v)).trans (hData v).2.1
  have hc_m : c ≤ m := by
    dsimp only [m]
    linarith only [mul_nonneg hDec hc.le, div_nonneg hc.le hN.le]
  have hr := mul_le_mul_of_nonneg_right hc_m he.le
  have hδe : δ ≤ m*e := by
    have h := div_le_div_of_nonneg_right (hCold.trans (min_le_left _ _)) hN.le
    change δ ≤ c*e/N at h
    rw [mul_div_right_comm] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    dsimp only [m]
    linarith only [hc.le,mul_nonneg hDec hc.le]
  have htE (v : K) : |t v| + criticalFlowHistoryDecayConstant*(c*e) ≤ m*e := by
    have htv := (hData v).2.2.1.trans (hCold.trans (min_le_left _ _))
    have hLe : |t v| + criticalFlowHistoryDecayConstant*(c*e) ≤
        c*e + criticalFlowHistoryDecayConstant*(c*e) := add_le_add htv le_rfl
    refine hLe.trans ?_
    have hm' : c+criticalFlowHistoryDecayConstant*c ≤ m := by
      dsimp only [m]
      linarith only [div_nonneg hc.le hN.le]
    calc
      _ = (c+criticalFlowHistoryDecayConstant*c)*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm' he.le
  obtain ⟨hInitial,hBeta⟩ := hCont (fun v => (τ, y v)) (continuous_const.prodMk hy) V (c*e) (m*e) δ B₀ (mul_pos hm he)
    (by rw [mul_comm]; exact (le_div_iff₀ hm).mp (hemax.trans (min_le_right _ _)))
    (mul_nonneg hc.le he.le) hr (div_nonneg hδ hN.le) hδe htE hCoeff hOrd hTrim
  apply hMatch W s b P (hs.trans (min_le_left _ _)) e d he
    (hemax.trans ((min_le_left _ _).trans (min_le_left _ _))) hd hd₁ hCold hChart (fun u => w (τ, u)) V
  · intro v
    obtain ⟨hr,hT,ht,hj⟩ := hData v
    exact ⟨hr,(packetFour_trimNorm_le_of_weights_le (trim v) (hsp v) (le_max_left _ _)
      (zero_le_one.trans hρ₁) (le_max_left _ _)).trans hT,ht,hj⟩
  · exact hInitial
  · exact hBeta

/-- On a supplied member, living on the same corrected
endpoint, the outer norm pays both the continuity reserve and the
untrimmed norm. The cold zero-word estimate pays the matching-map
readouts. The ball multiplier precedes the cold amplitude and endpoint
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFive_uniformPhysicalTunedMatch_of_trajectoryAndOuterBudgets
    (support : ℝ) (hsupport : 0 < support) (κcap : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S c₀ κ ρ₀ : ℝ, 0 < S ∧ 0 < c₀ ∧ 0 < κ ∧ κ ≤ κcap.val ∧ 1 ≤ ρ₀ ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} (s : {u : ℝ // 0 < u}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → s.val ≤ 1 →
    ∀ {T : Type} [TopologicalSpace T] [FirstCountableTopology T] [LocallyCompactSpace T] [CompactSpace T] [Nonempty T]
      (w : T × DressedSourceParameter s.val b → W.weights),
    let O (v : T × DressedSourceParameter s.val b) := P.O (w v) v.2
    (∀ ν, Continuous fun v => (O v).shell.p ν) →
    (Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) => (O v.1).A v.2) →
    (Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) => (O v.1).shell.chi v.2) →
    (∀ ν, Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) =>
      linearDispersion (O v.1).shell ν v.2) →
    (∀ ν, Continuous fun v : (T × DressedSourceParameter s.val b) × (ℝ × ℝ) =>
      localDispersion (O v.1).shell ν v.2) →
    ∀ (ε : ConditionalRGDegreeParameter) (a c : {u : ℝ // 0 < u}) (ρ η c₁ cΓ : ℝ),
      ρ₀ ≤ ρ → 0 < η → 0 < c₁ → 0 < cΓ → 4*κ*Real.sqrt s.val + η ≤ a.val →
      4/ε.val ≤ c.val → 4*ρ ≤ ε.val⁻¹ →
      (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 →
      ∃ E M L₀ e₀ : ℝ, 0 < E ∧ 0 < M ∧ 0 < L₀ ∧ 0 < e₀ ∧

      ∀ {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
        {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (sites : ℕ ≃ HexCoord)
        (e d X : ℝ), 0 < e → e ≤ e₀ → 0 < d → d ≤ 1 → 0 ≤ X →
        E*d ≤ min (c₀*e) (e^2) → M*d ≤ b*s.val →
        let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
        let L := 6*(2*ρ)^2+(2*ρ)^4
        (c₁/cΓ)*X ≤ 1 → (c₁/cΓ)*((A+L*M)*d) ≤ 1 → (A+L*M)^2*d ≤ 1 →
        ∀ hMark : ∀ v, firstBulkSourceMarkedNorm
          (movingFirstStepBulkKernel Q (P.K (w v)) P.packingSize (P.packing (w v)) sites v.2) a c 0 ≤ ENNReal.ofReal d,
        let U (v : T × DressedSourceParameter s.val b) :=
          physicalT2OuterInput Q P (w v) v.2 sites a c ((hMark v).trans_lt ENNReal.ofReal_lt_top)
        (∀ I, Continuous fun v => movingFirstStepSignedKernel Q (P.K (w v)) P.packingSize
          (P.packing (w v)) 1 sites v.2 I) →
        (∀ v, (U v).normAt (2*κ) (4*ρ) s.val ≤ ENNReal.ofReal X) →
        (∀ v, JetKernelTreeShellControl (sourceRGShellPairing (O v) (movingNativeCorrectionSymbol (O v)))
          (2*κ) (infraredScale (O v).shell 0) c₁ cΓ) →
        ∀ τ : T,
        ∃ (y : DressedSourceParameter s.val b) (x : SourceCriticalCoordinates),
          let A := O (τ, y)
          let G := physicalNativeShellChart (movingNativeChart A)
          let V := physicalNativeUVBulkKernel A (U (τ, y))
          let C := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
          let H := sourceCriticalHistoryOfCoordinates C.quartic.re x
          let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
          let z := criticalComplexScalarHistory G (fun j => (H.lambda j : ℂ))
          physicalChartParameterNorm y.val ≤ M*d ∧ ‖x‖ ≤ L₀*d ∧ ‖x‖ ≤ c₀*e ∧
          V.PhysicalReal ∧ SourceCriticalHistoryReal H ∧
          SourceCriticalForwardStep (sourceSampledCausalCriticalBeta G V) H ∧
          C = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j+1) : ℂ))).localCoefficients 0 ∧
          (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
          ∀ j, 0 < R.Z j := by
  obtain ⟨κ₁,hκ₁,hData⟩ := physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets
  let κmax : {x : ℝ // 0 < x} := ⟨min κ₁ κcap.val,lt_min hκ₁ κcap.property⟩
  obtain ⟨S,_,c₀,κ,ρ₀,hS,_,hc₀,hκ,hκmax,hρ₀,hMatch⟩ :=
    physicalPacketFive_uniformTunedMatch_of_trajectoryComparison_and_endpointBudgets support hsupport κmax hTrajectory hBrouwer
  refine ⟨S,c₀,κ,ρ₀,hS,hc₀,hκ,hκmax.trans (min_le_right _ _),hρ₀,?_⟩
  intro W s b P hs hs₁ T _ _ _ _ _ w O hp hA hχ hLin hDisp ε a c ρ η c₁ cΓ hρ hη h₁ hΓ hSpace hDegree hρDegree hGram
  have hρ₁ := hρ₀.trans hρ
  have hρPos : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hρ₂ : 2*ρ ≤ ε.val⁻¹ := (show 2*ρ ≤ 4*ρ by linarith).trans hρDegree
  obtain ⟨E,hE,hData⟩ := hData ⟨κ,hκ⟩ (hκmax.trans (min_le_left _ _)) s ρ η c₁ cΓ hρ₁ hη h₁ hΓ
  obtain ⟨M,L₀,hM,hL₀,hMatch⟩ := hMatch E hE
  obtain ⟨e₀,he₀,hMatch⟩ := hMatch W s b P hs w hp hA hχ hLin hDisp
  refine ⟨E,M,L₀,e₀,hE,hM,hL₀,he₀,?_⟩
  intro Ξ _ D β hβ ξ hξ Q sites e d X he he₀ hd hd₁ hX hCold hBall A L hSmall hColdSmall hColdBranch
    hMark U hSigned hU hShell τ
  let Y := DressedSourceParameter s.val b
  let parameterCompact : CompactSpace Y := isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  let parameterLocallyCompact : LocallyCompactSpace Y := inferInstance
  let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  let parameterNonempty : Nonempty Y := ⟨y₀⟩
  let G (v : T × Y) := physicalNativeShellChart (movingNativeChart (O v))
  let V (v : T × Y) := physicalNativeUVBulkKernel (O v) (U v)
  have hOuterScale (v : T × Y) : (O v).shell.dStar = s := (P.chart (w v) v.2).1
  have hScale (v : T × Y) : infraredScale (O v).shell 0 = s.val := by
    rw [infraredScale,pow_zero,div_one,hOuterScale]
  have hShell' (v : T × Y) : JetKernelTreeShellControl
      (sourceRGShellPairing (O v) (movingNativeCorrectionSymbol (O v))) (2*κ) s.val c₁ cΓ :=
    (hScale v) ▸ hShell v
  have hGram' : 1 / Real.sqrt 2 + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 := by
    rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    exact hGram
  have hCoeffs := physicalPacketFive_correctedEndpoint_continuous_on_weightCurve_of_outerCoefficients
    s O hOuterScale hp hA hχ hDisp U
    (by positivity : 0 < 2*κ) (by positivity : 0 < 2*ρ) h₁.le hΓ hX hSmall hGram'
    (fun y => by rw [← mul_assoc,show (2 : ℝ)*2 = 4 by norm_num]; exact hU y) hShell'
    (physicalPacketFive_outerInput_continuous_on_weightCurve_of_signedCoefficients Q P w Prod.snd
      (continuous_subtype_val.comp continuous_snd) hp sites a c
      (fun v => (hMark v).trans_lt ENNReal.ofReal_lt_top) hSigned)
  let X' := (6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*X
  have hOrd (y : T × Y) : (V y).normAt κ ρ₀ (infraredScale (G y).shell 0) ≤ ENNReal.ofReal X' := by
    have hU' : (U y).normAt (2*κ) (2*ρ) (infraredScale (O y).shell 0) ≤ ENNReal.ofReal X := by
      rw [hScale y]
      exact (packetFour_trimNorm_le_of_weights_le (U y) s.property.le le_rfl
        (by positivity : 0 ≤ 2*ρ) (by linarith : 2*ρ ≤ 4*ρ)).trans (hU y)
    have hV := physicalNativeUVBulkKernel_normAt_le_of_outerNorm (O y) (U y) (hShell y)
      (by positivity : 0 < 2*ρ) hGram hX hU' hSmall
    exact (packetFour_trimNorm_le_of_weights_le (V y)
      (div_pos (G y).shell.dStar.property (by positivity)).le (by linarith : κ ≤ 2*κ)
      (zero_le_one.trans hρ₀) (hρ.trans (by linarith))).trans hV
  let K := {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ M*d}
  let y (v : K) : Y := ⟨v.val,v.property.trans hBall⟩
  have hCont : Continuous y := continuous_induced_rng.mpr continuous_subtype_val
  have hData' (v : K) := hData Q P (w (τ, y v)) (y v) sites ε a c hs₁ hSpace hDegree hρ₂ hGram
    M d hM.le hd.le ((physicalChartParameter_norm_le_chartNorm v.val).trans v.property)
    hColdSmall hColdBranch (hShell (τ, y v)) (hMark (τ, y v))
  have hData'' (v : K) :
      (V (τ, y v)).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (G (τ, y v))) _ (V (τ, y v)) (G (τ, y v)).shell 0).normAt κ ρ₀
        (infraredScale (G (τ, y v)).shell 0) ≤ ENNReal.ofReal (E*d) ∧
      |((V (τ, y v)).localReadout (infraredScale (criticalHalfCutoff (G (τ, y v))).shell 0)).quartic.re| ≤ E*d ∧
      ‖packetFourMatchingParameter (criticalPlusQuadratic
        (((V (τ, y v)).localReadout (infraredScale (criticalHalfCutoff (G (τ, y v))).shell 0)).nu,
          fun wi => ((V (τ, y v)).localReadout (infraredScale (criticalHalfCutoff (G (τ, y v))).shell 0)).slope wi.1 wi.2)) -
        v.val‖ ≤ E*d := by
    obtain ⟨hReal,hTrim,ht,hJets⟩ := hData' v
    have hsₙ : 0 ≤ infraredScale (G (τ, y v)).shell 0 := (div_pos (G (τ, y v)).shell.dStar.property (by positivity)).le
    refine ⟨hReal,?_,ht,hJets⟩
    exact (packetFour_trimNorm_le_of_weights_le _ hsₙ le_rfl (zero_le_one.trans hρ₀) hρ).trans hTrim
  obtain ⟨v,x,hMatch⟩ := hMatch τ e d he he₀ hd hd₁ hCold hBall (fun v => V (τ, y v)) X'
    (fun n l z => (hCoeffs n l z).comp (continuous_const.prodMk hCont)) (fun v => hOrd (τ, y v)) hData''
  exact ⟨y v,x,v.property,hMatch.1,hMatch.2.1,(hData' v).1,hMatch.2.2⟩

end TiltedIsing.Impl.RG.Packet3
