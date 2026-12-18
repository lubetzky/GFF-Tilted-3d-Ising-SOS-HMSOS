-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Tactic
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CriticalFlowBrouwer
import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
import TiltedIsing.Impl.RG.CriticalFlowColdOrdinary
import TiltedIsing.Impl.RG.CriticalFlowCurvatureShells
import TiltedIsing.Impl.RG.CriticalFlowMatchedShells
import TiltedIsing.Impl.RG.CriticalFlowMatchingCurvature
import TiltedIsing.Impl.RG.CriticalFlowMovingChart
import TiltedIsing.Impl.RG.CriticalFlowNativeReference
import TiltedIsing.Impl.RG.CriticalFlowOuterCoefficients
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.CriticalFlowUniformOriginalComparison
import TiltedIsing.Impl.RG.CriticalFlowUniformScalarContinuity
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.Transfer.HmsosSampledCausalReadouts
import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import all TiltedIsing.Impl.RG.CriticalFlowColdMatching
import all TiltedIsing.Impl.RG.CriticalFlowMovingForcing
import all TiltedIsing.Impl.RG.CriticalFlowPairedHistory

/-! # Selection with the original source disc -/

public section

namespace TiltedIsing.Impl.RG.P188

open Dimers Filter Lozenge Weak51 Packet3 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal Topology

noncomputable section

local instance p188SelectionOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Carry the original marked seed and signed source expansion through the
 match. The degree floor can use the outer support bound,
which fixes the uniform Gram budget before selecting the initial scale.
The radius is chosen before temperature and the match uses the original
compensated zero word. See Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]. -/
theorem packet4_of_externalInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (degreeFloor : Pos → Pos)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) :
    ∃ support κ : Pos, ∀ cap : Pos, ∃ (S : Selection F W support) (R : ℝ≥0),
      S.s.val ≤ cap.val ∧ (degreeFloor support).val ≤ S.ε.val⁻¹ ∧ 0 < R ∧ R ≤ 1 ∧ Packet4 S κ R := by
  classical
  obtain ⟨support, rate, hSupport, hRate, hSelect⟩ :=
    physicalItem4_selectMember_with_scaleRate F hF W hexistence hparity hbulk
  have hTrajectory := physicalPacketFour_trajectoryComparison_of_proposition10 support hSupport hPrinted
  obtain ⟨κF, Sf, hSf, hFixed⟩ : ∃ (κF : Pos) (Sf : ℝ), 0 < Sf ∧
      ∀ (s : Pos) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ Sf →
      ∀ i y, CriticalFlowFixedDispersionStatement
        (physicalNativeShellChart (movingNativeChart (P.O i y))) κF := by
    by_cases hShell : Nonempty InfraredShellData
    · obtain ⟨E⟩ := hShell
      obtain ⟨κF, Sf, hSf, hFixed⟩ :=
        physicalPacketFour_fixedDispersion_of_proposition10 E support hSupport hPrinted
      exact ⟨κF, Sf, hSf, hFixed W⟩
    · exact ⟨⟨1, one_pos⟩, 1, one_pos, fun _ _ P _ i y => (hShell ⟨(P.O i y).shell⟩).elim⟩
  refine ⟨⟨support,hSupport⟩, κF, fun cap => ?_⟩
  let c := degreeFloor ⟨support,hSupport⟩
  let κ₀ := rate/8
  have hκ₀ : 0 < κ₀ := div_pos hRate (by norm_num)
  obtain ⟨T,κc,c₁,cΓ,_,_,_,_,hT,hκc,h₁,hΓ,_,_,_,_,hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  obtain ⟨κRead,hκRead,hColdRead⟩ := physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets
  let κmax : {u : ℝ // 0 < u} := ⟨min (min κ₀ (κc/2)) κRead,
    lt_min (lt_min hκ₀ (half_pos hκc)) hκRead⟩
  obtain ⟨S,c₀,κ,ρ₀,hS,hc₀,hκ,hκmax,hρ₀,hMatch⟩ :=
    physicalPacketFour_uniformPhysicalMatchWithLinearBound_of_trajectoryAndOuterBudgets support hSupport κmax hTrajectory hBrouwer
  obtain ⟨Ssh,eSh,κsh,c₁sh,cΓsh,hSsh,heSh,hκsh,h₁sh,hΓsh,hShellMatched⟩ :=
    physicalPacketFour_matchedShells_of_supportBound support hSupport
  obtain ⟨κcalc,hκcalc,hChoose⟩ :=
    @jetFlow_choose_calculus_constants TiltedIsing.Impl.Transfer.lastMode_commonF54SamplingKernel
  let κcmp : {u : ℝ // 0 < u} := ⟨min (min κ κcalc) (κsh/2),
    lt_min (lt_min hκ hκcalc) (half_pos hκsh)⟩
  obtain ⟨Ccmp,hCmpκ,hCmp₁,hCmpΓ,hCalc⟩ := hChoose κcmp
    ((min_le_left _ _).trans (min_le_right _ _)) c₁sh cΓsh h₁sh hΓsh
  obtain ⟨rCmp,hrCmp,hCompare⟩ := physicalPacketFour_uniformOriginalComparison_of_matchedBudgets Ccmp hCalc
  have hCmpκMatch : Ccmp.κ ≤ κ := hCmpκ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCmpκShell : Ccmp.κ ≤ κsh/2 := hCmpκ.le.trans (min_le_right _ _)
  have hSqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hStrongκ : Real.sqrt 2 * Ccmp.κ ≤ 2*κ :=
    mul_le_mul hSqrt hCmpκMatch Ccmp.κ_pos.le (by norm_num)
  have hStrongκShell : Real.sqrt 2 * Ccmp.κ ≤ κsh :=
    (mul_le_mul_of_nonneg_right hSqrt Ccmp.κ_pos.le).trans (by linarith only [hCmpκShell])
  let ρ := max ρ₀ (max Ccmp.ρ (max c.val (1+16*Real.sqrt cΓ)))
  have hCmpρ : Ccmp.ρ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := zero_lt_one.trans_le (hρ₀.trans (le_max_left _ _))
  let ε : ConditionalRGDegreeParameter := ⟨(1+4*ρ)⁻¹,inv_pos.mpr (by positivity),
    inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hερ : 4*ρ ≤ ε.val⁻¹ := by dsimp only [ε]; rw [inv_inv]; linarith
  have hDegree : c.val ≤ ε.val⁻¹ := by
    have hcρ : c.val ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val,div_pos (by norm_num) ε.property.1⟩
  have hc : 4/ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hGram : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 := by
    have hh : 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1/8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρ)]
      linarith [show 1+16*Real.sqrt cΓ ≤ ρ from (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))]
    have h := jetSharp_normalization_reserve 1 (by simp)
    simp only [norm_one,mul_one] at h
    linarith
  let X := cΓ/(2*c₁)
  have hX : 0 < X := div_pos hΓ (by positivity)
  have hSmall : (c₁/cΓ)*X ≤ 1 := by
    have h : (c₁/cΓ)*X = 1/2 := by dsimp only [X]; field_simp
    rw [h]; norm_num
  let L₄ := 6*(4*ρ)^2+(4*ρ)^4
  have hL₄ : 0 < L₄ := by dsimp only [L₄]; positivity
  let bCap := X/(2*L₄)
  have hbCap : 0 < bCap := div_pos hX (by positivity)
  let cap' := min cap.val (min Sf 1)
  have hcap' : 0 < cap' := lt_min cap.property (lt_min hSf one_pos)
  obtain ⟨s,b,P,hs,hb,pressure,a,R,B,q,ha,hR,hR₁,hB,hq,hMarked⟩ :=
    hSelect ε (min cap' (min S (min T Ssh))) bCap (lt_min hcap' (lt_min hS (lt_min hT hSsh))) hbCap
  have hsSf : s.val ≤ Sf := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs₁ : s.val ≤ 1 := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsCap : s.val ≤ cap.val := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSpace : 4*κ₀*Real.sqrt s.val + a.val/2 ≤ a.val := by
    calc
      _ = (rate*Real.sqrt s.val)/2 + a.val/2 := by dsimp only [κ₀]; ring
      _ ≤ a.val := by linarith only [ha]
  have hsS := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsRest := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsT := hsRest.trans (min_le_left _ _)
  have hsSh := hsRest.trans (min_le_right _ _)
  let η := a.val/2
  have hη : 0 < η := half_pos a.property
  have hκ₀' : κ ≤ κ₀ := hκmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSpace' : 4*κ*Real.sqrt s.val + η ≤ a.val := by
    exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ₀' (by norm_num))
      (Real.sqrt_nonneg _)) le_rfl).trans hSpace
  have hComp : L₄*(b*s.val) ≤ X/2 := by
    have hh : b*s.val ≤ bCap := (mul_le_of_le_one_right P.hb.le hs₁).trans hb
    refine (mul_le_mul_of_nonneg_left hh hL₄.le).trans_eq ?_
    dsimp only [bCap]; field_simp
  have hOuter := physicalVacuumFirstChange_outerNormCap_of_markedNorm ε ⟨2*κ,by positivity⟩ c
    s.val b η (4*ρ) X B q s.property hs₁ P.hb.le hη (by positivity) hερ hc hX hB.le hq hComp
  have hSigned := physicalPacketFour_signedFirstStep_continuous_of_pressure F.D P pressure hexistence hparity
  have hShell (i : W.weights) (y : DressedSourceParameter s.val b) :=
    ((hPair i.val (P.fast i) rfl ((P.support_eq i).le) hsT y (P.O i y) (P.chart i y)).1.1).some
  have hShrink (i : W.weights) (y : DressedSourceParameter s.val b) :=
    (hShell i y).shrinkSpatialExponent (show 0 ≤ 2*κ by positivity)
      (by have h := hκmax.trans ((min_le_left _ _).trans (min_le_right κ₀ (κc/2))); linarith)
  obtain ⟨E,M,L₀,e₀,hE,hM,hL₀,he₀,hMatch⟩ := hMatch s b P hsS hs₁ ε a c ρ η c₁ cΓ
    (le_max_left _ _) hη h₁ hΓ hSpace' hc hερ hGram
  obtain ⟨Eread,hEread,hRead⟩ := hColdRead ⟨κ,hκ⟩ (hκmax.trans (min_le_right _ _))
    s ρ η c₁ cΓ (hρ₀.trans (le_max_left _ _)) hη h₁ hΓ
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let m := 1+c₀+criticalFlowHistoryDecayConstant*c₀
  have hm : 0 < m := by dsimp only [m]; positivity
  let e := min e₀ (min rCmp eSh / m)
  have he : 0 < e := lt_min he₀ (div_pos (lt_min hrCmp heSh) hm)
  let u := m*e
  have hUcap : u ≤ min rCmp eSh := by
    change m*e ≤ min rCmp eSh
    rw [mul_comm m e]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  have heu : e ≤ u := by
    apply le_mul_of_one_le_left he.le
    dsimp only [m]
    linarith only [hc₀.le,mul_nonneg hDecay hc₀.le]
  let C₄ := Eread + criticalFlowHistoryDecayConstant * L₀
  have hC₄ : 0 < C₄ := by dsimp only [C₄]; positivity
  let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
  let L := 6*(2*ρ)^2+(2*ρ)^4
  let N := max 1 (A+L*M)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hAL : 0 ≤ A+L*M := by dsimp only [A,L]; positivity
  let r := min 1 (min ((min (c₀*e) (e^2))/E) (min (b*s.val/M) (min (X/N) (1/N^2))))
  have hr : 0 < r := lt_min one_pos (lt_min (div_pos (lt_min (mul_pos hc₀ he) (by positivity)) hE)
    (lt_min (div_pos (mul_pos P.hb s.property) hM) (lt_min (div_pos hX hN) (by positivity))))
  have hEventually := (tendsto_order.1 (firstBulkRate_tendsto_zero B q hq)).2 r hr
  let Ord := (6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*(A+L*M)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hOrd : 0 < Ord := by dsimp only [Ord,A,L]; positivity
  let δden := 3*Ccmp.cS
  have hδden : 0 < δden := mul_pos (by norm_num) Ccmp.cS_pos
  let rRead := min (e/Eread) (min (e/Ord) (δden*e/Eread))
  have hrRead : 0 < rRead := lt_min (div_pos he hEread)
    (lt_min (div_pos he hOrd) (div_pos (mul_pos hδden he) hEread))
  have hReadEventually := (tendsto_order.1 (firstBulkRate_tendsto_zero B q hq)).2 rRead hrRead
  have hMatched : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange)
      (t : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ t.val
        (coefficientRgSlopeMemSlice F.range t.property β))
      let d := coefficientRgMovingScale B q β
      ∃ (v : {y : DressedSourceParameter s.val b // firstBulkSourceMarkedNorm
          (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y)
            a c 0 ≤ ENNReal.ofReal d} × SourceCriticalCoordinates),
        let T : Packet8NativeTrajectoryAt hβ t.property i.val d :=
          ⟨W, support, s, b, P, i, rfl, sites, a, ε, v.1.val, v.1.property, v.2⟩
        T.IsMatched ∧ physicalChartParameterNorm T.parameter.val ≤ M*d ∧
          |T.initialReadout.quartic.re| ≤ Eread*d ∧ ‖T.coordinates.2.2‖ ≤ L₀*d ∧
          |T.quarticLimit| ≤ C₄*d ∧ Seed T B R := by
    filter_upwards [hMarked,hOuter,hSigned,hEventually,hReadEventually] with
      β hMarkedβ hOuterβ hSignedβ hDsmall hReadSmall
    obtain ⟨_,hMarkedβ⟩ := hMarkedβ
    intro hβ t i sites Q d
    have hd : 0 < d := by dsimp only [d,coefficientRgMovingScale]; positivity
    have hle : d ≤ r := hDsmall.le
    have hd₁ : d ≤ 1 := hle.trans (min_le_left _ _)
    have hECold : E*d ≤ min (c₀*e) (e^2) := by
      have h := (le_div_iff₀ hE).mp (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [mul_comm] at h
    have hdTail := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hBall : M*d ≤ b*s.val := by
      have h := (le_div_iff₀ hM).mp (hle.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      rwa [mul_comm] at h
    have hNCold : N*d ≤ X := by
      have h := (le_div_iff₀ hN).mp (hdTail.trans (min_le_left _ _))
      rwa [mul_comm] at h
    have hNBranch : (A+L*M)^2*d ≤ 1 := by
      have h := (le_div_iff₀ (sq_pos_of_pos hN)).mp (hdTail.trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hAL (le_max_right _ _) 2) hd.le).trans
        (by rwa [mul_comm] at h)
    have hStrong : (c₁/cΓ)*((A+L*M)*d) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le).trans hNCold)
        (div_nonneg h₁.le hΓ.le)).trans hSmall
    have hMark (y : DressedSourceParameter s.val b) : firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d := by
      have h := (hMarkedβ t i y sites).1 0 hR.le
      rw [NNReal.coe_zero, add_zero] at h
      exact h
    have hOuterBound (y : DressedSourceParameter s.val b) :
        (physicalT2OuterInput Q P i y sites a c ((hMark y).trans_lt ENNReal.ofReal_lt_top)).normAt
          (2*κ) (4*ρ) s.val ≤ ENNReal.ofReal X := by
      have hWidth : 2*(2*κ)*Real.sqrt s.val + η ≤ a.val := by
        rw [show 2*(2*κ) = 4*κ by ring]
        exact hSpace'
      obtain ⟨hp,hK,hU⟩ := hOuterβ Q P.packingSize (P.packing i) sites (P.K i) y (P.O i y)
        a (congrArg Subtype.val (P.chart i y).1) hWidth (hMark y)
      change (coefficientRgCompensatedInitialInteraction
        (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
          (movingNativeScale (P.O i y).shell.dStar) (P.O i y).shell.p hp hK).toJetKernel
        (P.O i y).shell.dStar.val y.val).normAt (2*κ) (4*ρ) s.val ≤ _
      have hOScale : (P.O i y).shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
      rw [hOScale]
      exact hU
    obtain ⟨y,x,hy,hLinear,hx,hV,hH,hForward,hInit,hRatio,hZ⟩ := hMatch i Q sites e d X he (min_le_left _ _) hd hd₁ hX.le
      hECold hBall hSmall hStrong hNBranch hMark
      (fun I => hSignedβ hβ t.val (coefficientRgSlopeMemSlice F.range t.property β) Q i sites I)
      hOuterBound (hShrink i)
    let O := P.O i y
    let N := movingNativeChart O
    let G := physicalNativeShellChart N
    let V := physicalNativeUVBulkKernel O
      (physicalT2OuterInput Q P i y sites a c ((hMark y).trans_lt ENNReal.ofReal_lt_top))
    let J := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
    let H := sourceCriticalHistoryOfCoordinates J.quartic.re x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
    let ζ (k : ℕ) := 1 + (R.z (k+1) : ℂ)
    let g := criticalCausalShells (criticalHalfCutoff G)
      (criticalMatchingShell (criticalHalfCutoff G) (adaptedInfraredCutoff G 0) false) R.z R.Z false
    have hyNorm : ‖y.val‖ ≤ M*d := (physicalChartParameter_norm_le_chartNorm y.val).trans hy
    have hRead' := hRead Q P i y sites ε a c hs₁ hSpace' hc
      ((show 2*ρ ≤ 4*ρ by linarith).trans hερ) hGram M d hM.le hd.le hyNorm
      hStrong hNBranch (hShrink i y) (hMark y)
    obtain ⟨_, hTrim, ht, _⟩ := hRead'
    have hVOrd := physicalPacketFour_coldOrdinary_of_markedAndChartBudget Q P i y sites ε a c
      ⟨2*κ,by positivity⟩ hs₁ hη
      (by rw [show 2*(2*κ) = 4*κ by ring]; exact hSpace') hc
      (by positivity : 0 < 2*ρ) ((show 2*ρ ≤ 4*ρ by linarith).trans hερ)
      hM.le hd.le hyNorm hGram (hMark y) (hShrink i y) hStrong
    have hScale : 0 ≤ infraredScale G.shell 0 :=
      (div_pos G.shell.dStar.property (by positivity)).le
    have hρnonneg : 0 ≤ Ccmp.ρ := zero_le_one.trans Ccmp.rho_ge_one
    have hδsmall : Eread*d ≤ δden*e := by
      rw [mul_comm Eread d]
      exact (le_div_iff₀ hEread).mp (hReadSmall.le.trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    let δ := Eread*d/δden
    have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hEread.le hd.le) hδden.le
    have hδu : δ ≤ u := ((div_le_iff₀ hδden).mpr (by rwa [mul_comm e δden])).trans heu
    have hδeq : δden*δ = Eread*d := by dsimp only [δ]; field_simp
    have hTrimCmp : (@JetKernel.trim (jetF54SamplingKernel G) _ V G.shell 0).normAt
        Ccmp.κ Ccmp.ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal (3*Ccmp.cS*δ) := by
      change _ ≤ ENNReal.ofReal (δden*δ)
      rw [hδeq]
      exact (packetFour_trimNorm_le_of_weights_le _ hScale hCmpκMatch hρnonneg hCmpρ).trans hTrim
    have hOrdSmall : Ord*d ≤ e := by
      rw [mul_comm Ord d]
      exact (le_div_iff₀ hOrd).mp (hReadSmall.le.trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hOrdCmp : V.normAt (Real.sqrt 2 * Ccmp.κ) Ccmp.ρ (infraredScale G.shell 0) ≤
        ENNReal.ofReal u :=
      (packetFour_trimNorm_le_of_weights_le _ hScale hStrongκ hρnonneg
        (hCmpρ.trans (show ρ ≤ 2*ρ by linarith))).trans
        (hVOrd.trans (ENNReal.ofReal_le_ofReal (hOrdSmall.trans heu)))
    have hQuartic : |J.quartic.re| ≤ e := by
      apply ht.trans
      rw [mul_comm Eread d]
      exact (le_div_iff₀ hEread).mp (hReadSmall.le.trans (min_le_left _ _))
    have hcu : c₀*e ≤ u := by
      apply mul_le_mul_of_nonneg_right _ he.le
      dsimp only [m]
      linarith only [mul_nonneg hDecay hc₀.le]
    have hHSmall : SourceCriticalHistorySmall H u (c₀*e) :=
      sourceCriticalHistorySmall_of_coordinates (mul_nonneg hc₀.le he.le) hcu
        (calc
          _ ≤ e + criticalFlowHistoryDecayConstant * (c₀*e) := add_le_add hQuartic le_rfl
          _ ≤ u := by dsimp only [u,m]; nlinarith only [mul_nonneg hc₀.le he.le]) x hx
    have hLocal j := packetFour_historyLocal_le H ζ (mul_nonneg hc₀.le he.le) hHSmall j
    have hRatioBound (j : ℕ) : |R.z j| ≤ e := by
      simpa only [(hRatio j).1, Complex.norm_real, Real.norm_eq_abs] using (hRatio j).2.1.le
    have hDiv (j : ℕ) : ‖ζ j - 1‖ ≤ u := by
      simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using
        (hRatioBound (j+1)).trans heu
    have hShellAt (j : ℕ) : SourceRGShellBounds G j κsh c₁sh cΓsh (g j) :=
      hShellMatched W s b P hsSh i y R.z R.z_zero
        (fun k => (hRatioBound k).trans (heu.trans (hUcap.trans (min_le_right _ _)))) j
    have hShrinkShell (j : ℕ) (w : ℝ) (hw : 0 ≤ w) (hws : w ≤ κsh) :
        SourceRGShellBounds G j w Ccmp.c₁ Ccmp.cΓ (g j) := by
      rw [hCmp₁,hCmpΓ]
      obtain ⟨⟨hSupport,⟨hTree⟩⟩,hSmooth⟩ := hShellAt j
      exact ⟨⟨hSupport,⟨hTree.shrinkSpatialExponent hw hws⟩⟩,hSmooth⟩
    have hCoord : ‖x.2.2‖ ≤ L₀*d := (norm_snd_le _).trans ((norm_snd_le _).trans hLinear)
    have hLimit : |criticalHistoryQuarticLimit J.quartic.re x.2.2| ≤ C₄*d := by
      let t := J.quartic.re
      let ℓ := criticalHistoryQuarticLimit t x.2.2
      calc
        |ℓ| ≤ |ℓ-t| + |t| := by simpa only [sub_add_cancel] using abs_add_le (ℓ-t) t
        _ ≤ criticalFlowHistoryDecayConstant * (L₀*d) + Eread*d :=
          add_le_add ((criticalHistoryQuarticLimit_sub_initial_le t x.2.2).trans
            (mul_le_mul_of_nonneg_left hCoord hDecay)) ht
        _ = C₄*d := by dsimp only [C₄]; ring
    have hAction := hCompare N V H hV hH hForward u δ hδ hδu (hUcap.trans (min_le_left _ _))
      hOrdCmp hTrimCmp hInit (fun j => (hRatio j).1) hDiv hLocal
      (fun j => hShrinkShell j Ccmp.κ Ccmp.κ_pos.le
        (hCmpκShell.trans (half_le_self hκsh.le)))
      (hShrinkShell 0 (Real.sqrt 2 * Ccmp.κ) (by positivity [Ccmp.κ_pos]) hStrongκShell)
    refine ⟨⟨⟨y,hMark y⟩,x⟩, ⟨⟨M,hM,hy⟩,hV,hH,hForward,hInit,⟨e,he,hRatio⟩,hZ,hAction⟩,
      hy,ht,hCoord,hLimit,?_⟩
    refine ⟨?_, (hMarkedβ t i y sites).2⟩
    intro ρ hρ
    have h := (hMarkedβ t i y sites).1 ρ hρ
    rw [mul_add] at h
    exact h
  obtain ⟨start,hStart⟩ := eventually_atTop.1 (hMatched.and hF.2.2.1)
  let cold (β : ℝ) (h : start ≤ β) := (hStart β h).2
  let S₀ : Selection F W ⟨support,hSupport⟩ :=
    ⟨ε,s,b,P,a,⟨B,hB⟩,⟨q,hq⟩,start,cold,
      fun β h t i sites => ((hStart β h).1 (cold β h) t i sites).choose⟩
  refine ⟨S₀,R,hsCap,hDegree,hR,hR₁,hFixed s b P hsSf,
    ⟨M,hM⟩,⟨Eread,hEread⟩,⟨L₀,hL₀⟩,⟨C₄,hC₄⟩,?_⟩
  exact Filter.Eventually.of_forall fun β h t i sites =>
    ((hStart β h).1 (cold β h) t i sites).choose_spec

end

end TiltedIsing.Impl.RG.P188
