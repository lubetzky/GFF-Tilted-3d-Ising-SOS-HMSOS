-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingC3FirstStep
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3SelectedHistory
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3Tuning
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TrialContinuity
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3GeometryBound
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningEndpointBounds
import TiltedIsing.Impl.RG.CoefficientSplitting
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TrialTrim
import all TiltedIsing.Impl.RG.CriticalFlowTunedEndpoint
import all TiltedIsing.Impl.Transfer.DeletedDeterminantDressedCompact
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import TiltedIsing.Impl.RG.WitnessMovingC3TrialContinuity
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MemberCertification
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalExplicitMarkedRate

/-! # Fixed-weight matching on the selected C.3 first step -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Grassmann Lozenge Packet3 Transfer Filter Set
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal Topology

local instance packet6WitnessMovingC3MatchedUniformOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- A single selected C.3 first step with its compensated output at each
prescribed liquid weight and admitted slope. -/
@[expose] def Packet6MatchedMembersOnSlopesC3
    (F : Family) {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    (MP : CoefficientRgMatchedFlowParameters)
    (P : C3FirstStepMember W support MP.s₀ MP.bStar) : Prop :=
  ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
      let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
      ∃ (y : DressedSourceParameter MP.s₀.val MP.bStar)
        (O : CoefficientRgMatchedBulkFlowOutput (P.O i y) MP.κ MP.ρ),
      O.IsMatchedFlowMemberC3 MP D β hβ ξ.val hξ i.val ∧
      O.TiedToMatchedMemberAtC3 D β hβ ξ.val hξ i.val
        MP.s₀ MP.bStar MP.a MP.c MP.r P.C (P.K i) ∧
      ∃ (Q : RGCoefficientSplitCertificate D β hβ ξ.val hξ)
        (hp : ∀ ω ω', ω ≠ ω' →
          2 * MP.r.val < momentumTorusDistance ((P.O i y).shell.p ω) ((P.O i y).shell.p ω'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
          (P.packing i) 1 sites y) MP.a MP.c ≠ ⊤),
        O.InitialFromCompensated (movingFirstStepPhysicalInteraction Q P.packingSize
          (P.packing i) (P.K i) y sites MP.a MP.c MP.r (P.O i y).shell.p hp hK).toJetKernel
          MP.s₀.val y.val

/-- Match every prescribed weight on one selected C.3 first step. The
temperature threshold is shared across the fixed-weight solves. -/
theorem packet6_matchedMembers_of_selectedStep_uniformC3
    (hBrouwer : BrouwerFixedPointInput) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput) (hPrinted : GMT17Proposition10Input)
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (i₀ : W.weights) :
    ∃ (c : {u : ℝ // 0 < u}) (extExponent extBound support η : ℝ),
      0 < extBound ∧ 0 < support ∧ 0 < η ∧
      ∀ (cap scaleCap : ℝ), 0 < cap → 0 < scaleCap →
        ∃ (MP : CoefficientRgMatchedFlowParameters)
          (P : C3FirstStepMember W support MP.s₀ MP.bStar),
          P.d ≤ cap ∧ MP.s₀.val ≤ scaleCap ∧ MP.s₀.val ≤ 1 ∧ MP.c = c ∧
          P.C.externalExponent ≤ extExponent ∧ P.C.externalMass ≤ extBound ∧
          η * Real.sqrt MP.s₀.val ≤ P.C.rowExponent ∧
          η * Real.sqrt MP.s₀.val ≤ P.C.externalExponent ∧
          (∀ i y k, k ∈ momentumSquare →
            ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ P.C.ordinaryMass) ∧
          (∀ i y,
            Summable (fun x => firstIntegrationSpatialWeight (η * Real.sqrt MP.s₀.val) x *
              ‖dressedSourceFastSpatialMatrixElement (P.fast i) y x‖) ∧
            firstStepPlanarWeightedNorm (η * Real.sqrt MP.s₀.val)
              (dressedSourceFastSpatialMatrixElement (P.fast i) y) ≤ P.C.rowMass) ∧
          Packet6MatchedMembersOnSlopesC3 F MP P := by
  obtain ⟨extExponent, extBound, support, η, floor, hExtBound, hSupport, hη, hFloor, select⟩ :=
    packet6_scaledFirstStepKeepC3 F W hexistence hparity
  let rate := min (min (η / 4) (1 / 4)) (floor / 96)
  have hRate : 0 < rate := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  obtain ⟨T, κtrim, hT, hκtrim, trim⟩ := physicalPacketFive_c3TrialTrim_of_endpointBudget
  let κmax : {u : ℝ // 0 < u} := ⟨min (rate / 8) κtrim, lt_min (by positivity) hκtrim⟩
  obtain ⟨S, bcap, α, B, ηTrial, δ₀, M, hS, hbcap, hα, hB, hηTrial, hδ₀, hM, budget,
      κ, ρ, hκ, hκmax, hρ, solve⟩ :=
    physicalPacketFive_c3Match_of_trialBudgets_and_continuity honeycombInfraredShellData
      F.D W hexistence hparity hPrinted hBrouwer support hSupport κmax
  obtain ⟨S', C, hS', hCκ, hContinuity⟩ :=
    physicalPacketFive_c3UniformTrialContinuity_of_initialBudgets support hSupport κmax
  obtain ⟨ST, eT, Aref, CT, hST, heT, hAref, hCTκ, hHistory⟩ :=
    physicalPacketFive_c3HistoryBounds_of_initialTrim support hSupport κmax
  obtain ⟨SG, Jgeo, hSG, hJgeo, hGeo⟩ := physicalPacketFive_c3Geometry_on_member W
  let k := max κ (max C.κ CT.κ)
  let l := max ρ (max C.ρ CT.ρ)
  have hk : 0 < k := hκ.trans_le (le_max_left _ _)
  have hl : 0 < l := zero_lt_one.trans_le (hρ.trans (le_max_left _ _))
  have hkMax : k ≤ κmax.val := max_le hκmax (max_le hCκ hCTκ)
  let ε : ConditionalRGDegreeParameter := ⟨min (min (1 / 2) eT) (1 / (Real.sqrt 2 * l)),
    lt_min (lt_min (by norm_num) heT) (by positivity),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)⟩
  have hεT : ε.val ≤ eT := (min_le_left _ _).trans (min_le_right _ _)
  have hDegree : Real.sqrt 2 * l * ε.val ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * l)).mp (min_le_right _ _)
  have hρdeg : l ≤ ε.val⁻¹ := by
    rw [← mul_one ε.val⁻¹]
    apply (le_inv_mul_iff₀' ε.property.1).mpr
    have hsqrt : 1 ≤ Real.sqrt 2 := by norm_num
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl.le hsqrt) ε.property.1.le).trans hDegree
  let c : {u : ℝ // 0 < u} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
  have hcOne : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨Sf, Bf, _, _, hSf, hBf, _, _, _⟩ :=
    physicalPacketFive_c3FlatReference_of_externalInputs honeycombInfraredShellData F.D W
      hexistence hparity hPrinted
  refine ⟨c, extExponent, extBound, support, η, hExtBound, hSupport, hη, ?_⟩
  intro cap scaleCap hcap hScaleCap
  let scaleLimit := min scaleCap (min Sf (min S (min S' (min ST SG))))
  let bCap := min Bf (min bcap 1)
  obtain ⟨s, b, P, hdCap, hs, hs₁, hb, hExtExp, hExt, hRates, ⟨a₀, E, hRate₀, hSpatial⟩,
    ⟨env, hEnv⟩, ⟨row, hRow₀, hRow, hRowK⟩, hA, hFastRows⟩ :=
    select c.val cap scaleLimit bCap c.property.le hcap
      (lt_min hScaleCap (lt_min hSf (lt_min hS (lt_min hS' (lt_min hST hSG))))) (lt_min hBf (lt_min hbcap one_pos))
  have hsCap : s.val ≤ scaleCap := hs.trans (min_le_left _ _)
  have hs : s.val ≤ min Sf (min S (min S' (min ST SG))) := hs.trans (min_le_right _ _)
  have hsS : s.val ≤ S := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsSTG : s.val ≤ min S' (min ST SG) :=
    hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsS' : s.val ≤ S' := hsSTG.trans (min_le_left _ _)
  have hsTree : s.val ≤ ST := hsSTG.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsGeom : s.val ≤ SG := hsSTG.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbSolve : b ≤ bcap := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbOne : b ≤ 1 := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  let pressure : C3FirstStepPressure P ε :=
    ⟨floor, hFloor, hSpatial.numerical.pressure, fun ⟨i⟩ =>
      (mul_le_mul_of_nonneg_right (hSpatial.numerical.external_cost i)
        (Real.sqrt_nonneg _)).trans hSpatial.numerical.margin⟩
  obtain ⟨a, _, Cd, cd, _, _, _, _, hCd, hcd, haEq, hMarked⟩ :=
    physicalItem4_markedRate_at_explicitRate hexistence hparity P.K F.D c hcOne hSpatial
  have ha : rate * Real.sqrt s.val ≤ a.val := by
    rw [haEq]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine le_min ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (le_min ?_ ?_)) ?_
    · have h := mul_le_mul_of_nonneg_right (show rate ≤ η / 4 from
          (min_le_left _ _).trans (min_le_left _ _)) (Real.sqrt_nonneg s.val)
      linarith
    · have h := mul_le_mul_of_nonneg_right (show rate ≤ 1 / 4 from
          (min_le_left _ _).trans (min_le_right _ _)) (Real.sqrt_nonneg s.val)
      have hs' : Real.sqrt s.val ≤ 1 := (Real.sqrt_le_sqrt hs₁).trans_eq Real.sqrt_one
      linarith
    · have h := mul_le_mul_of_nonneg_right (show rate ≤ floor / 96 from min_le_right _ _)
        (Real.sqrt_nonneg s.val)
      have hs' : Real.sqrt s.val ≤ 1 := (Real.sqrt_le_sqrt hs₁).trans_eq Real.sqrt_one
      linarith [mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ floor / 96)]
  letI : TopologicalSpace W.weights := ⊥
  letI : DiscreteTopology W.weights := ⟨rfl⟩
  let Y := DressedSourceParameter s.val b
  let X := W.weights × Y
  let i (u : X) := u.1
  let y (u : X) := u.2
  let D (u : X) := P.O (i u) (y u)
  let p (u : X) := physicalDispersionPlusPoint (sourceFastSetup (P.fast (i u)) (y u))
  letI : CompactSpace Y := dressedSourceParameter_compactSpace s.val b
  letI : Nonempty X := ⟨i₀, ⟨0, by simp [physicalChartParameterNorm, mul_nonneg P.hb.le s.property.le]⟩⟩
  letI : LocallyCompactSpace Y := ⟨fun u n hn => by
    obtain ⟨m, hm, hClosed, hmn⟩ := exists_mem_nhds_isClosed_subset hn
    exact ⟨m, hm, hmn, hClosed.isCompact⟩⟩
  have hpCont : Continuous p :=
    continuous_prod_of_discrete_left.mpr (fun j => (P.fast j).toSmall.plusPoint_continuous)
  have hw : Continuous fun u => coefficientRgLiquidWeightCoordinates (i u).val :=
    (continuous_of_discreteTopology :
      Continuous fun j : W.weights => coefficientRgLiquidWeightCoordinates j.val).comp continuous_fst
  obtain ⟨hPoints, hMatrix, _, hLinear, hDisp, hCutoff⟩ :=
    physicalPacketFive_c3OuterChart_continuous_on_weightCurve P i y p hw
      (continuous_subtype_val.comp continuous_snd) hpCont (fun _ => rfl) (fun u => by
        change bareGradientCoordinates (P.source (i u)).chart.D (p u) - (y u).val.2 = _
        rw [show (P.source (i u)).chart.D = kasteleynBareDispersion (i u).val from
          congrArg (fun S : DressedDispersionSourceData => S.chart.D) (P.source_eq (i u))])
  obtain ⟨emax, hemax, historyContinuity⟩ :=
    hContinuity W s b P hsS' i y hPoints hMatrix hLinear hDisp
  have hc : 4 / ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hWidth : 2 * k * Real.sqrt s.val + a.val / 2 ≤ a.val := by
    have hkRate : k ≤ rate / 8 := hkMax.trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right hkRate (Real.sqrt_nonneg s.val)
    linarith [ha, a.property]
  obtain ⟨J, hJ, trial⟩ := physicalPacketFive_c3TrialEndpoint_of_signedContinuity (Ξ := ℝ × ℝ)
    P hs₁ ε a c hc hk hl hρdeg hWidth
  let L := max J (max (T * J) ((T * J) / (3 * C.cS)))
  have hJL : J ≤ L := le_max_left _ _
  have hTL : T * J ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : T * J ≤ 3 * C.cS * L := by
    rw [mul_comm (3 * C.cS), ← div_le_iff₀ (by positivity [C.cS_pos] : 0 < 3 * C.cS)]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hL : 0 < L := hJ.trans_le hJL
  let scale := max M (α * B)
  have hScalePos : 0 < scale := hM.trans_le (le_max_left _ _)
  let cHist := criticalFlowHistoryDecayConstant
  have hcHist : 0 ≤ cHist := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let comp := 2 + 64 * Real.rpow ε.val (-(2 : ℝ)) * M
  have hCompPos : 0 < comp := by dsimp [comp]; positivity
  let A := max 1 (max scale (max comp (T / (3 * CT.cS))))
  have hApos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hScaleA : scale ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hCompA : comp ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hTreeA : T ≤ 3 * CT.cS * A := by
    rw [mul_comm (3 * CT.cS), ← div_le_iff₀ (by positivity [CT.cS_pos] : 0 < 3 * CT.cS)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Cfit := max (3 + cHist) (max (Aref * (1 + cHist)^2) Jgeo)
  have hCfit : 0 < Cfit := (by positivity : 0 < 3 + cHist).trans_le (le_max_left _ _)
  let MP : CoefficientRgMatchedFlowParameters :=
    { Cd := (A * L) * Cd, cd := cd, C := Cfit
      Cd_pos := mul_pos (mul_pos hApos hL) hCd, cd_pos := hcd, C_pos := hCfit
      rDecay := criticalHistoryExponent, rDecay_pos := by norm_num [criticalHistoryExponent]
      s₀ := s, bStar := b, κ := CT.κ, ρ := ε.val / 2, ε := ε.val, a := a, c := c, r := s }
  have hρMP : 0 < MP.ρ := half_pos ε.property.1
  have hρεMP : MP.ρ ≤ MP.ε := by change ε.val / 2 ≤ ε.val; linarith [ε.property.1]
  have hρCT : MP.ρ ≤ CT.ρ := by
    have h : MP.ρ ≤ 1 := by change ε.val / 2 ≤ 1; linarith [ε.property.2]
    exact h.trans CT.rho_ge_one
  refine ⟨MP, P, hdCap, hsCap, hs₁, rfl, hExtExp, hExt, (hRates i₀).1, (hRates i₀).2,
    hA, hFastRows, ?_⟩
  have hLimit : Tendsto (fun β => L * coefficientRgMovingScale Cd cd β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero Cd cd hcd).const_mul L
  have hLimitB : Tendsto (fun β => B * (L * coefficientRgMovingScale Cd cd β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul B
  have hLimitM : Tendsto (fun β => M * (L * coefficientRgMovingScale Cd cd β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul M
  have hGlobal : Tendsto (coefficientRgMovingScale MP.Cd MP.cd) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hGlobalAct := hGlobal.const_mul (1 + cHist)
  rw [mul_zero] at hGlobalAct
  have hGlobalNorm := (hGlobal.pow 2).const_mul MP.C
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at hGlobalNorm
  have hSigned := physicalPacketFive_c3SignedFirstStep_continuous_on_weightCurve_of_jointRows F.D P pressure
    hexistence hparity env hEnv row hRow₀ hRow hRowK i y hw hCutoff (fun u => hA (i u) (y u))
  filter_upwards [hMarked, hSigned, hLimitB.eventually_le_const (lt_min hηTrial hemax),
    hLimit.eventually_le_const hδ₀, hLimitM.eventually_lt_const (mul_pos P.hb s.property),
    hGlobal.eventually_le_const hρMP, hGlobal.eventually_le_const (sq_pos_of_pos ε.property.1),
    hGlobalAct.eventually_le_const ε.property.1, hGlobalNorm.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with β hMarked hSigned he hδ hMargin hdρ hdSq hdAct hdN
  intro Dβ hβ ξ iTarget sites
  let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  obtain ⟨Q⟩ := propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val hξ
  let d₀ := coefficientRgMovingScale Cd cd β
  let d := L * d₀
  have hd₀ : 0 < d₀ := mul_pos hCd (Real.exp_pos _)
  have hd : 0 < d := mul_pos hL hd₀
  let e := B * d
  let r := α * e
  obtain ⟨hde, hre, ht0⟩ := budget d hd (he.trans (min_le_left _ _))
  have hr : 0 ≤ r := (mul_pos hα (mul_pos hB hd)).le
  obtain ⟨hp, hU, hEnd, hReal, hMass, hSlope, _, hSmall⟩ :=
    trial Q sites i y (hSigned hβ ξ.val hξ Q sites) hPoints d₀ hd₀.le
      (fun u => by
        simpa only [d₀, coefficientRgMovingScale, NNReal.coe_zero, add_zero] using
          hMarked hβ ξ.val hξ Q (i u) (y u) P.packingSize (P.packing (i u)) sites 0 bot_le)
  let G (u : X) := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing (i u))
    (P.K (i u)) (y u) sites a c s (D u).shell.p (hp u) (hU u)
  let U (u : X) := (G u).toJetKernel
  have hCoeff : ∀ n m z, Continuous fun u => (U u).value n m z :=
    packetFive_firstStepKernel_continuous_of_signedCoefficients Q P.packingSize
      (fun u => P.packing (i u)) sites (fun u => P.K (i u)) y a c (fun _ => s)
      (fun u => (D u).shell.p) hPoints hp hU (hSigned hβ ξ.val hξ Q sites)
  have hScale (u : X) : (D u).shell.dStar = s := (P.chart (i u) (y u)).1
  have hOuter (u : X) : infraredScale (D u).shell 0 = s.val := by
    simp [infraredScale, hScale u]
  have hHalf (u : X) : infraredScale (criticalHalfCutoff (D u)).shell 0 = s.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ, hOuter u]
  have htrim (u : X) :
      (@JetKernel.trim (jetF54SamplingKernel (D u)) _ (U u) (D u).shell 0).normAt
        k l (infraredScale (D u).shell 0) ≤ ENNReal.ofReal (T * (J * d₀)) := by
    apply trim (D u) ⟨k, hk⟩ (hkMax.trans (min_le_right _ _)) l hl.le
      ε hDegree (G u) rfl (J * d₀) (mul_nonneg hJ.le hd₀.le)
    rw [hScale u]
    exact (hEnd u).1
  have mono (u : X) (V : JetKernel (D u).shell.p) (t a' b' : ℝ) (ht : 0 ≤ t)
      (ha' : a' ≤ k) (hb' : 0 ≤ b') (hb'l : b' ≤ l) :
      V.normAt a' b' t ≤ V.normAt k l t :=
    (V.normAt_le_of_spatialWeight_le ht ha').trans
      (V.normAt_le_of_degreeWeight_le ht hb' hb'l)
  have htSmall (u : X) : |((U u).localReadout (s.val / 2)).quartic.re| ≤ d :=
    (hSmall u).2.trans (mul_le_mul_of_nonneg_right hJL hd₀.le)
  let f (z : Y) : X := (iTarget, z)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have hForce := (historyContinuity f hf (fun z => U (f z)) r e d (J * d₀)
    (mul_pos hB hd) (he.trans (min_le_right _ _)) hr hre hd.le hde
    (fun u => by
      change |((U (f u)).localReadout (infraredScale (criticalHalfCutoff (D (f u))).shell 0)).quartic.re| +
        criticalFlowHistoryDecayConstant * r ≤ e
      rw [hHalf (f u)]
      exact (add_le_add (htSmall (f u)) le_rfl).trans ht0)
    (fun n a x => (hCoeff n a x).comp hf)
    (fun u => (mono (f u) (U (f u)) s.val C.κ C.ρ s.property.le
      ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans C.rho_ge_one)
      ((le_max_left _ _).trans (le_max_right _ _))).trans (hEnd (f u)).2.1)
    (fun u => (mono (f u) (@JetKernel.trim (jetF54SamplingKernel (D (f u))) _ (U (f u)) (D (f u)).shell 0)
      (infraredScale (D (f u)).shell 0) C.κ C.ρ (by rw [hOuter (f u)]; exact s.property.le)
      ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans C.rho_ge_one)
      ((le_max_left _ _).trans (le_max_right _ _))).trans
      ((htrim (f u)).trans (ENNReal.ofReal_le_ofReal (by
        dsimp [d]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCL hd₀.le))))).2
  have hHalfFixed (u : Y) : infraredScale (criticalHalfCutoff (P.O iTarget u)).shell 0 = s.val / 2 :=
    hHalf (f u)
  obtain ⟨z, x, hz, hx, hRealX, _, hForward, hInit⟩ :=
    solve s b P hsS hbSolve (fun _ => iTarget) (fun z => U (f z)) d
      hd (he.trans (min_le_left _ _)) hδ hMargin
      (fun z => ((mono (f z) (U (f z)) s.val κ ρ s.property.le
        (le_max_left _ _) (zero_le_one.trans hρ) (le_max_left _ _)).trans
          (hEnd (f z)).2.1).trans_lt ENNReal.ofReal_lt_top)
      (fun z => (hReal (f z)).1) (fun z => (hReal (f z)).2)
      ⟨hMass.comp hf, hSlope.comp hf⟩
      (fun z => (hSmall (f z)).1.trans (mul_le_mul_of_nonneg_right hJL hd₀.le))
      (fun z => (mono (f z) (@JetKernel.trim (jetF54SamplingKernel (D (f z))) _
        (U (f z)) (D (f z)).shell 0) (infraredScale (D (f z)).shell 0) κ ρ
        (by rw [hOuter (f z)]; exact s.property.le) (le_max_left _ _) (zero_le_one.trans hρ)
        (le_max_left _ _)).trans ((htrim (f z)).trans (ENNReal.ofReal_le_ofReal (by
          dsimp [d]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hTL hd₀.le))))
      (fun z => htSmall (f z))
      (fun j => by simpa only [id_eq, i, y, f, hHalfFixed] using hForce j)
  let dG := coefficientRgMovingScale MP.Cd MP.cd β
  have hdG : dG = A * d := by simp only [dG, MP, coefficientRgMovingScale, d, d₀]; ring
  have hdGpos : 0 < dG := by rw [hdG]; exact mul_pos hApos hd
  have hzG : physicalChartParameterNorm z.val ≤ dG := by
    rw [hdG]
    exact hz.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hScaleA) hd.le)
  have hxG : ‖x‖ ≤ dG := by
    rw [hdG]
    exact hx.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hScaleA) hd.le)
  have htG : |((U (f z)).localReadout (s.val / 2)).quartic.re| ≤ dG := by
    rw [hdG]
    exact (htSmall _).trans (le_mul_of_one_le_left hd.le (le_max_left _ _))
  let ν := i (f z)
  let O := D (f z)
  let V := coefficientRgCompensatedInitialInteraction (U (f z)) s.val z.val
  let t := ((U (f z)).localReadout (s.val / 2)).quartic.re
  let H := sourceCriticalHistoryOfCoordinates t x
  let κT : {u : ℝ // 0 < u} := ⟨CT.κ, CT.κ_pos⟩
  have hκT : CT.κ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hρT : CT.ρ ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  have hOrd : conditionalRGInfraredEndpointNorm ε O.shell.dStar κT (G (f z)).kernel ≤ ENNReal.ofReal d := by
    rw [hScale]
    exact (conditionalRGInfraredEndpointNorm_le_of_tuningWeights (ε := ε) (ε' := ε)
      (κ := κT) (κ' := ⟨k, hk⟩) le_rfl hκT _).trans
      ((hEnd (f z)).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJL hd₀.le)))
  have hFin : (U (f z)).FiniteAt CT.κ CT.ρ (infraredScale O.shell 0) := by
    rw [hOuter]
    exact ((mono (f z) (U (f z)) s.val CT.κ CT.ρ s.property.le hκT
      (zero_le_one.trans CT.rho_ge_one) hρT).trans (hEnd (f z)).2.1).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hTrimEq, hEndV⟩ := physicalPacketFive_c3CompensationBounds_of_orderedEndpoint O (G (f z))
    rfl ε κT CT.ρ d M (zero_lt_one.trans_le CT.rho_ge_one) hd.le hM.le z.val hz hOrd hFin
  rw [show infraredScale O.shell 0 = s.val from hOuter (f z)] at hTrimEq hEndV
  have hEndV' := hEndV.trans (ENNReal.ofReal_le_ofReal
    (show comp * d ≤ dG by rw [hdG]; exact mul_le_mul_of_nonneg_right hCompA hd.le))
  have hTrimV : (@JetKernel.trim (jetF54SamplingKernel O) _ V O.shell 0).normAt
      CT.κ CT.ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal (3 * CT.cS * dG) := by
    change (@JetKernel.trim (jetF54SamplingKernel O) _ V O.shell 0) =
      (@JetKernel.trim (jetF54SamplingKernel O) _ (U (f z)) O.shell 0) at hTrimEq
    rw [hTrimEq]
    refine (mono (f z) _ (infraredScale O.shell 0) CT.κ CT.ρ
      (by rw [show infraredScale O.shell 0 = s.val from hOuter (f z)]; exact s.property.le) hκT
      (zero_le_one.trans CT.rho_ge_one) hρT).trans ((htrim (f z)).trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      T * (J * d₀) ≤ T * d :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJL hd₀.le) hT.le
      _ ≤ (3 * CT.cS * A) * d := mul_le_mul_of_nonneg_right hTreeA hd.le
      _ = _ := by rw [hdG]; ring
  have hH : SourceCriticalHistorySmall H ε.val MP.ρ := by
    have h0 : |t| + cHist * dG ≤ ε.val :=
      (add_le_add htG le_rfl).trans (by nlinarith only [hdAct])
    have hdε := hdρ.trans hρεMP
    have hh := sourceCriticalHistorySmall_of_coordinates hdGpos.le hdε h0 x hxG
    exact ⟨hh.1, hh.2.1.trans (ENNReal.ofReal_le_ofReal hdρ), hh.2.2.1.trans hdρ, hρεMP⟩
  obtain ⟨hScalar, hTrees⟩ := hHistory W s b P hsTree ν z
  have hInputs := physicalPacketFive_c3SelectedHistoryInputs_of_rateBounds MP O V t dG Aref x
    hdGpos hAref hdρ hρεMP hxG htG hdAct (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hRealX hForward
    (by rw [show infraredScale (criticalHalfCutoff O).shell 0 = s.val / 2 from hHalf (f z)]; exact hInit)
    (fun e he heε hl => (hScalar H.lambda e he (heε.trans hεT) hl).2)
    (hTrees V H ε.val MP.ρ dG MP.κ MP.ρ ε.property.1 hεT hρMP.le hH
      hdGpos.le (hdρ.trans hρεMP) le_rfl hρMP.le hρCT hTrimV)
  have hPress : firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * c.val) *
      Real.sqrt P.C.scale ≤ freeDimerPressure ν.val / 32 := by
    have h := pressure.margin (show Nonempty W.weights from ⟨ν⟩)
    exact h.trans (div_le_div_of_nonneg_right (by simpa only [P.weight_eq ν] using pressure.pressure ν)
      (by norm_num))
  have hCgeo : Jgeo ≤ MP.C := (le_max_right _ _).trans (le_max_right _ _)
  have hGeom := (hGeo P hsGeom hbOne ν z).trans
    ((mul_le_mul_of_nonneg_left hzG hJgeo.le).trans
      (mul_le_mul_of_nonneg_right hCgeo hdGpos.le))
  have hInputs' : CoefficientRgSampledMatchedHistoryInputs MP O V
      ((U (f z)).localReadout (infraredScale (criticalHalfCutoff O).shell 0)).quartic.re dG dG x := by
    rw [show infraredScale (criticalHalfCutoff O).shell 0 = s.val / 2 from hHalf (f z)]
    exact hInputs
  obtain ⟨out, hβO, hwO, hCdO, hcdO, hεO, hδO, hBudgetO, hBounds, hFree, hCausal,
    hDisp, hLocal, hShell, hInitO⟩ :=
    coefficientRgSampledMatchedOutput_of_historyInputs MP O ν.val V x β _ dG hdGpos.le hdSq
      rfl ε κT rfl rfl hEndV' le_rfl hdN hGeom hInputs'
  have hComp : out.toProduction.InitialFromCompensated (U (f z)) s.val z.val := hInitO
  have hTie := physicalPacketFive_c3Tie_of_initialFromCompensated Q MP P ν z sites
    (hp (f z)) (hU (f z)) hcOne hPress out.toProduction hComp
  exact ⟨z, out.toProduction, ⟨hβO, hwO, hCdO, hcdO, hεO, hδO, hBudgetO, hBounds,
    hFree, hCausal, hDisp, hLocal, hShell, P.C, P.K iTarget, hTie⟩, hTie,
    Q, hp (f z), hU (f z), hComp⟩

end TiltedIsing.Impl.RG.Weak51
