-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowProposition10
public import TiltedIsing.Impl.RG.CriticalFlowHistory
public import TiltedIsing.Impl.RG.CriticalFlowTunedPhysicalMatch
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
import TiltedIsing.Impl.RG.CriticalFlowMovingChart
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Joint tuning on a supplied pressure member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal Topology

local instance packetFiveTunedMatchOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Choose cutoff and degree reserves before receiving the pressure member.
On that member, the cold marked mass pays the Brouwer solve
and the matched history on its corrected endpoint. The proof uses the honeycomb-parity,
free-liquid, Brouwer fixed-point and GMT17 inputs. The marked mass in this helper is subsequently supplied
by (Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFive_tunedMatch_on_member_of_markedMass
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (support rate : ℝ)
    (hsupport : 0 < support) (hrate : 0 < rate)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hBrouwer : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input) :
    ∃ S R : ℝ, 0 < S ∧ 0 < R ∧
      ∀ {s : {u : ℝ // 0 < u}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
      s.val ≤ S → b ≤ 1 →
      ∀ (ε : ConditionalRGDegreeParameter), R ≤ ε.val⁻¹ →
      ∀ (_pressure : VacuumPacketOneOuterPressure P ε) (a : {u : ℝ // 0 < u}),
        rate * Real.sqrt s.val ≤ a.val →
      ∀ {T : Type} [TopologicalSpace T] [FirstCountableTopology T] [LocallyCompactSpace T] [CompactSpace T] [Nonempty T],
      ∀ (w : T × DressedSourceParameter s.val b → W.weights),
      let X := T × DressedSourceParameter s.val b
      let O (v : X) := P.O (w v) v.2
      (Continuous fun v => coefficientRgLiquidWeightCoordinates (w v).val) →
      (∀ ν, Continuous fun v => (O v).shell.p ν) →
      (Continuous fun v : X × (ℝ × ℝ) => (O v.1).A v.2) →
      (Continuous fun v : X × (ℝ × ℝ) => (O v.1).shell.chi v.2) →
      (∀ ν, Continuous fun v : X × (ℝ × ℝ) => linearDispersion (O v.1).shell ν v.2) →
      (∀ ν, Continuous fun v : X × (ℝ × ℝ) => localDispersion (O v.1).shell ν v.2) →
      (Continuous fun v : X × (ℝ × ℝ) =>
        physicalDispersionCutoff (sourceFastSetup (P.fast (w v.1)) v.1.2) v.2) →
      (∃ A : ℝ, ∀ i y k, k ∈ momentumSquare →
        ‖movingFastCovarianceSymbol (sourceFastSetup (P.fast i) y) k‖ ≤ A) →
      (∃ envelope : HexCoord → ℝ, ∀ i, (P.K i).envelope = envelope) →
      (∃ row : HexCoord → ℝ, (∀ x, 0 ≤ row x) ∧
        Summable (fun x => firstIntegrationSpatialWeight P.C.externalExponent x * row x) ∧
        ∀ i y x, ‖(P.K i).externalKernel y x‖ ≤ row x) →
      ∀ Cd cd : ℝ, 0 < Cd → 0 < cd →
      ∃ C Y : ℝ, 0 < C ∧ 0 < Y ∧
      ∀ᶠ β : ℝ in atTop, let Fβ := F.D.slice β
        ∀ (hβ : β ∈ Fβ.betaRange) (ξ : F.K),
          let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
          let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ.val hξ)
          let c : {u : ℝ // 0 < u} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
          let d := coefficientRgMovingScale Cd cd β
          ∀ (sites : ℕ ≃ HexCoord),
            (∀ v : X, firstBulkSourceMarkedNorm
              (movingFirstStepBulkKernel Q (P.K (w v)) P.packingSize (P.packing (w v)) sites v.2)
              a c 0 ≤ ENNReal.ofReal d) →
          ∀ τ : T,
          ∃ (y : DressedSourceParameter s.val b)
            (hw : firstBulkSourceMarkedNorm
              (movingFirstStepBulkKernel Q (P.K (w (τ, y))) P.packingSize (P.packing (w (τ, y))) sites y) a c 0 < ⊤),
            let i := w (τ, y)
            let A := P.O i y
            let D := physicalNativeShellChart (movingNativeChart A)
            let V := physicalNativeUVBulkKernel A (physicalT2OuterInput Q P i y sites a c hw)
            physicalChartParameterNorm y.val ≤ Y * d ∧
            ∃ (κ ρ : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ),
              M.FlowIsCausal ∧ V.PhysicalReal ∧ M.initialInteraction = V ∧
              M.UniformBounds C criticalHistoryExponent ∧ M.dBeta ≤ d := by
  obtain ⟨S₁, κc, c₁, cΓ, _, _, _, _, hS₁, hκc, hc₁, hcΓ, _, _, _, _, hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hsupport
  obtain ⟨κRead, hκRead, hRead⟩ := physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets
  let κmax : {u : ℝ // 0 < u} := ⟨min (min (rate/8) (κc/2)) κRead,
    lt_min (lt_min (by positivity) (by positivity)) hκRead⟩
  have hTrajectory := physicalPacketFour_trajectoryComparison_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, c₀, κ, ρ₀, hS₂, hc₀, hκ, hκmax, hρ₀, hMatch⟩ :=
    physicalPacketFive_uniformPhysicalTunedMatch_of_trajectoryAndOuterBudgets
      support hsupport κmax hTrajectory hBrouwer
  obtain ⟨S₃, κt, ρt, hS₃, _, hκt, hρt, hCert⟩ :=
    physicalPacketFive_causalOutput_on_member_of_history W support hsupport ⟨κ,hκ⟩
  let ρ := max ρ₀ (max ρt (1 + 16*Real.sqrt cΓ))
  have hρ : 1 ≤ ρ := hρ₀.trans (le_max_left ..)
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hGram : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 := by
    have hh : 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1/8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρ)]
      linarith [show 1+16*Real.sqrt cΓ ≤ ρ from (le_max_right _ _).trans (le_max_right _ _)]
    have h := jetSharp_normalization_reserve 1 (by simp)
    simp only [norm_one, mul_one] at h
    linarith
  let X := cΓ/(2*c₁)
  have hX : 0 < X := div_pos hcΓ (by positivity)
  have hSmall : (c₁/cΓ)*X ≤ 1 := by
    have h : (c₁/cΓ)*X = 1/2 := by dsimp only [X]; field_simp
    rw [h]
    norm_num
  let B := 6*(4*ρ)^2+(4*ρ)^4
  have hB : 0 < B := by dsimp [B]; positivity
  let cap := min 1 (min (X/(2*B)) (min S₁ (min S₂ S₃)))
  have hcap : 0 < cap := lt_min one_pos
    (lt_min (div_pos hX (by positivity)) (lt_min hS₁ (lt_min hS₂ hS₃)))
  refine ⟨cap, 4*ρ, hcap, by positivity, ?_⟩
  intro s b P hs hb ε hερ pressure a ha T _ _ _ _ _ w Z O hw hp hA hχ hLin hDisp hCut hFast hEnv hRows
    Cd cd hCd hcd
  let Yp := DressedSourceParameter s.val b
  let parameterCompact : CompactSpace Yp := isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  let y₀ : Yp := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  let parameterNonempty : Nonempty Yp := ⟨y₀⟩
  obtain ⟨fastBound, hFast⟩ := hFast
  obtain ⟨envelope, hEnv⟩ := hEnv
  obtain ⟨row, hrow₀, hrow, hrowK⟩ := hRows
  have hs₁ : s.val ≤ 1 := hs.trans (min_le_left ..)
  have hsCaps := (hs.trans (min_le_right ..)).trans (min_le_right ..)
  have hsPair : s.val ≤ S₁ := hsCaps.trans (min_le_left ..)
  have hsMatch : s.val ≤ S₂ := (hsCaps.trans (min_le_right ..)).trans (min_le_left ..)
  have hsCert : s.val ≤ S₃ := (hsCaps.trans (min_le_right ..)).trans (min_le_right ..)
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
  let η := a.val/2
  have hη : 0 < η := half_pos a.property
  have hκrate : κ ≤ rate/8 := hκmax.trans ((min_le_left ..).trans (min_le_left ..))
  have hSpace : 4*κ*Real.sqrt s.val + η ≤ a.val := by
    have h := mul_le_mul_of_nonneg_right hκrate (Real.sqrt_nonneg s.val)
    dsimp only [η]
    nlinarith only [h, ha]
  have hc : 4/ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hερ₂ : 2*ρ ≤ ε.val⁻¹ := (by linarith : 2*ρ ≤ 4*ρ).trans hερ
  have hComp : (6*(4*ρ)^2+(4*ρ)^4)*(b*s.val) ≤ X/2 := by
    have h := (mul_le_of_le_one_left s.property.le hb).trans
      ((hs.trans (min_le_right ..)).trans (min_le_left ..))
    have h' := (le_div_iff₀ (show 0 < 2*B by positivity)).mp h
    change B*(b*s.val) ≤ X/2
    nlinarith only [h']
  have hOuter := physicalVacuumFirstChange_outerNormCap_of_markedNorm ε ⟨2*κ, by positivity⟩ c
    s.val b η (4*ρ) X Cd cd s.property hs₁ P.hb.le hη (by positivity) hερ hc hX hCd.le hcd hComp
  have hSigned := physicalPacketFive_signedFirstStep_continuous_on_weightCurve_of_jointRows
    F.D P pressure hexistence hparity envelope hEnv row hrow₀ hrow hrowK w Prod.snd hw hCut
    (fun v k hk => hFast (w v) v.2 k hk)
  have hShell (i : W.weights) (y : DressedSourceParameter s.val b) :=
    ((hPair i.val (P.fast i) rfl ((P.support_eq i).le) hsPair y (P.O i y) (P.chart i y)).1.1).some
  have hShrink (i : W.weights) (y : DressedSourceParameter s.val b) :=
    (hShell i y).shrinkSpatialExponent (show 0 ≤ 2*κ by positivity)
      (by have h := hκmax.trans ((min_le_left _ _).trans (min_le_right (rate/8) (κc/2))); linarith)
  obtain ⟨E, M, L₀, e₀, hE, hM, hL₀, he₀, hMatch⟩ :=
    hMatch s b P hsMatch hs₁ w hp hA hχ hLin hDisp ε a c ρ η c₁ cΓ (le_max_left ..) hη hc₁ hcΓ hSpace hc hερ hGram
  obtain ⟨Eread, hEread, hRead⟩ :=
    hRead ⟨κ,hκ⟩ (hκmax.trans (min_le_right ..)) s ρ η c₁ cΓ hρ hη hc₁ hcΓ
  obtain ⟨C, d₀, hC, hd₀, hCert⟩ :=
    hCert P hsCert hb a c Cd cd M L₀ Eread Eread hCd hcd hM hL₀ hEread hEread
  refine ⟨C, M, hC, hM, ?_⟩
  let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
  let L := 6*(2*ρ)^2+(2*ρ)^4
  let N := max 1 (A+L*M)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left ..)
  have hAL : 0 ≤ A+L*M := by dsimp only [A,L]; positivity
  let r := min 1 (min ((min (c₀*e₀) (e₀^2))/E) (min (b*s.val/M) (min (X/N) (1/N^2))))
  have hr : 0 < r := lt_min one_pos (lt_min (div_pos (lt_min (mul_pos hc₀ he₀) (by positivity)) hE)
    (lt_min (div_pos (mul_pos P.hb s.property) hM) (lt_min (div_pos hX hN) (by positivity))))
  have hDecay := firstBulkRate_tendsto_zero Cd cd hcd
  filter_upwards [hOuter, hSigned, hDecay.eventually_le_const hr,
    hDecay.eventually_le_const hd₀] with β hOuterβ hSignedβ hSmallβ hCertβ
  intro Fβ hβ ξ hξ Q c' d sites hMark τ
  have hd : 0 < d := mul_pos hCd (Real.exp_pos _)
  have hle : d ≤ r := hSmallβ
  have hd₁ : d ≤ 1 := hle.trans (min_le_left ..)
  have hECold : E*d ≤ min (c₀*e₀) (e₀^2) := by
    have h := (le_div_iff₀ hE).mp (hle.trans ((min_le_right ..).trans (min_le_left ..)))
    rwa [mul_comm] at h
  have hdTail := hle.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hBall : M*d ≤ b*s.val := by
    have h := (le_div_iff₀ hM).mp (hle.trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))))
    rwa [mul_comm] at h
  have hNCold : N*d ≤ X := by
    have h := (le_div_iff₀ hN).mp (hdTail.trans (min_le_left ..))
    rwa [mul_comm] at h
  have hNBranch : (A+L*M)^2*d ≤ 1 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hN)).mp (hdTail.trans (min_le_right ..))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hAL (le_max_right ..) 2) hd.le).trans
      (by rwa [mul_comm] at h)
  have hStrong : (c₁/cΓ)*((A+L*M)*d) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right ..) hd.le).trans hNCold)
      (div_nonneg hc₁.le hcΓ.le)).trans hSmall
  have hOuterBound (v : Z) :
      (physicalT2OuterInput Q P (w v) v.2 sites a c ((hMark v).trans_lt ENNReal.ofReal_lt_top)).normAt
        (2*κ) (4*ρ) s.val ≤ ENNReal.ofReal X := by
    have hWidth : 2*(2*κ)*Real.sqrt s.val + η ≤ a.val := by
      rw [show 2*(2*κ) = 4*κ by ring]
      exact hSpace
    obtain ⟨hp,hK,hU⟩ := hOuterβ Q P.packingSize (P.packing (w v)) sites (P.K (w v)) v.2 (P.O (w v) v.2)
      a (congrArg Subtype.val (P.chart (w v) v.2).1) hWidth (hMark v)
    change (coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing (w v)) (P.K (w v)) v.2 sites a c
        (movingNativeScale (P.O (w v) v.2).shell.dStar) (P.O (w v) v.2).shell.p hp hK).toJetKernel
      (P.O (w v) v.2).shell.dStar.val v.2.val).normAt (2*κ) (4*ρ) s.val ≤ _
    rw [congrArg Subtype.val (P.chart (w v) v.2).1]
    exact hU
  obtain ⟨y,x,hy,hLinear,_,hV,hReal,hForward,hInit,hRatio,_⟩ :=
    hMatch Q sites e₀ d X he₀ le_rfl hd hd₁ hX.le hECold hBall hSmall hStrong hNBranch hMark
      (hSignedβ hβ ξ.val hξ Q sites) hOuterBound (fun v => hShrink (w v) v.2) τ
  let i := w (τ, y)
  let hFinite := (hMark (τ, y)).trans_lt ENNReal.ofReal_lt_top
  let O := P.O i y
  let D := physicalNativeShellChart (movingNativeChart O)
  let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hFinite)
  have hyNorm := (physicalChartParameter_norm_le_chartNorm y.val).trans hy
  obtain ⟨_, hTrim, ht, _⟩ :=
    hRead Q P i y sites ε a c hs₁ hSpace hc hερ₂ hGram M d hM.le hd.le hyNorm
      hStrong hNBranch (hShrink i y) (hMark (τ, y))
  let U := @JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0
  have hTrim' : U.normAt κt ρt (infraredScale D.shell 0) ≤ ENNReal.ofReal (Eread*d) := by
    have hs₀ : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
    exact ((U.normAt_le_of_spatialWeight_le (ρ := ρt) hs₀ hκt).trans
      (U.normAt_le_of_degreeWeight_le hs₀ (zero_le_one.trans hρt)
        ((le_max_left ρt _).trans (le_max_right ρ₀ _)))).trans hTrim
  obtain ⟨ρFlow, flow, hCausal, hRealV, hSame, hBounds, hRate⟩ :=
    hCert β hCertβ i y V x hy hLinear ht hTrim' hV hReal hForward hInit (fun j => (hRatio j).1)
  exact ⟨y, hFinite, hy, κt, ρFlow, flow, hCausal, hRealV, hSame, hBounds, hRate.le⟩

end TiltedIsing.Impl.RG.Packet3
