-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSelectedQuarticBound
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeMatchedEndpoint
public import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
public import TiltedIsing.Impl.RG.CriticalFlowMovingChart
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # The native-chart causal match on a supplied marked packet member

On any member whose scale and dressed radius lie below caps
fixed by the support and an exterior floor rate, whose inverse degree
weight exceeds a fixed constant, whose spatial reserve is at least the
floor rate times the square root of the scale, and whose marked first-step
norm is bounded by `coefficientRgMovingScale Bmark qmark β` at every
dressed parameter, the Brouwer match and the cold endpoint
readouts give, at each large temperature, a dressed parameter carrying a
causal sampled matched output on the native chart of activity at most
`coefficientRgMovingScale Cd cd β` with uniform constants. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance nativeMatchedMemberOrderExactScale : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Retains the causal certificate’s exact cold scale. The Brouwer match of
`physicalPacketFour_uniformPhysicalMatchWithLinearBound_of_trajectoryAndOuterBudgets`
and the cold endpoint readouts feed
`physicalPacketFour_nativeMatchedEndpoint_of_selectedHistory`. -/
theorem physicalPacketFour_nativeMatchedEndpoint_on_markedMemberExactScale
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (support : ℝ) (hSupport : 0 < support) (floorRate : ℝ) (hFloor : 0 < floorRate)
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support)
    (hBrouwer : BrouwerFixedPointInput) :
    ∃ S bCap degree C₀ : ℝ, 0 < S ∧ 0 < bCap ∧ 0 < degree ∧ 0 < C₀ ∧
    ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ S → b ≤ bCap →
    ∀ (ε : ConditionalRGDegreeParameter) (_pressure : VacuumPacketOneOuterPressure P ε)
      (a : {x : ℝ // 0 < x}), degree ≤ ε.val⁻¹ → floorRate * Real.sqrt s.val ≤ a.val →
    ∀ (Bmark qmark : ℝ), 0 < Bmark → 0 < qmark →
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i)
        sites y) a c 0 ≤ ENNReal.ofReal (coefficientRgMovingScale Bmark qmark β)) →
    ∃ K M : ℝ, 1 ≤ K ∧ 0 ≤ M ∧
    ∀ (Cd cd : ℝ), K * Bmark ≤ Cd → 0 < cd → cd ≤ qmark →
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      let δ := coefficientRgMovingScale Cd cd β
      ∃ y : DressedSourceParameter s.val b, ‖y.val‖ ≤ M * δ ∧
      ∃ hw : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
        (P.packing i) sites y) a c 0 < ⊤,
      let V := physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hw)
      ∃ (κF ρF : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput
          (physicalNativeShellChart (movingNativeChart (P.O i y))) κF ρF),
        O.FlowIsCausal ∧ V.PhysicalReal ∧ O.initialInteraction = V ∧
        O.UniformBounds C₀ criticalHistoryExponent ∧ O.dBeta = δ := by
  obtain ⟨T,κc,c₁,cΓ,_,_,_,_,hT,hκc,h₁,hΓ,_,_,_,_,hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  obtain ⟨κRead,hκRead,hColdRead⟩ := physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets
  let κmax : {u : ℝ // 0 < u} := ⟨min (min (floorRate/8) (κc/2)) κRead,
    lt_min (lt_min (by positivity) (half_pos hκc)) hκRead⟩
  obtain ⟨S₄,c₀,κ,ρ₀,hS₄,hc₀,hκ,hκmax,hρ₀,hMatch⟩ :=
    physicalPacketFour_uniformPhysicalMatchWithLinearBound_of_trajectoryAndOuterBudgets
      support hSupport κmax hTrajectory hBrouwer
  have hκFloor : κ ≤ floorRate/8 := hκmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκPair : κ ≤ κc/2 := hκmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκRead' : κ ≤ κRead := hκmax.trans (min_le_right _ _)
  obtain ⟨SN,eN,C₀,κT,ρT,cT,hSN,heN,hC₀,hκT,hκTκ,hρT,hcT,hNative⟩ :=
    physicalPacketFour_nativeMatchedEndpoint_of_selectedHistory support hSupport ⟨κ,hκ⟩
  let ρ := max ρ₀ (max ρT (1+16*Real.sqrt cΓ))
  have hρ₀ρ : ρ₀ ≤ ρ := le_max_left _ _
  have hρTρ : ρT ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρ₁ : 1 ≤ ρ := hρ₀.trans hρ₀ρ
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hGram : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 := by
    have hh : 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1/8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρ)]
      linarith [show 1+16*Real.sqrt cΓ ≤ ρ from (le_max_right _ _).trans (le_max_right _ _)]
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
  let S := min (min S₄ SN) (min T 1)
  have hS : 0 < S := lt_min (lt_min hS₄ hSN) (lt_min hT one_pos)
  refine ⟨S, bCap, 4*ρ, C₀, hS, hbCap, by positivity, hC₀, ?_⟩
  intro s b P hs hb ε pressure a hερ hRate Bmark qmark hB hq hMarked
  have hsS : s.val ≤ S₄ := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsN : s.val ≤ SN := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsT : s.val ≤ T := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₁ : s.val ≤ 1 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  let η := a.val/2
  have hη : 0 < η := half_pos a.property
  have hSpace' : 4*κ*Real.sqrt s.val + η ≤ a.val := by
    have h := mul_le_mul_of_nonneg_right hκFloor (Real.sqrt_nonneg s.val)
    dsimp only [η]
    nlinarith only [h, hRate]
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val,div_pos (by norm_num) ε.property.1⟩
  have hc : 4/ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hρ₂ : 2*ρ ≤ ε.val⁻¹ := (show 2*ρ ≤ 4*ρ by linarith).trans hερ
  have hComp : L₄*(b*s.val) ≤ X/2 := by
    have hh : b*s.val ≤ bCap := (mul_le_of_le_one_right P.hb.le hs₁).trans hb
    refine (mul_le_mul_of_nonneg_left hh hL₄.le).trans_eq ?_
    dsimp only [bCap]; field_simp
  have hOuter := physicalVacuumFirstChange_outerNormCap_of_markedNorm ε ⟨2*κ,by positivity⟩ c
    s.val b η (4*ρ) X Bmark qmark s.property hs₁ P.hb.le hη (by positivity) hερ hc hX hB.le hq
    hComp
  have hSigned := physicalPacketFour_signedFirstStep_continuous_of_pressure F.D P pressure
    hexistence hparity
  have hShell (i : W.weights) (y : DressedSourceParameter s.val b) :=
    ((hPair i.val (P.fast i) rfl ((P.support_eq i).le) hsT y (P.O i y) (P.chart i y)).1.1).some
  have hShrink (i : W.weights) (y : DressedSourceParameter s.val b) :=
    (hShell i y).shrinkSpatialExponent (show 0 ≤ 2*κ by positivity) (by linarith only [hκPair])
  obtain ⟨E,M,L₀,e₀,hE,hM,hL₀,he₀,hMatch⟩ := hMatch s b P hsS hs₁ ε a c ρ η c₁ cΓ
    hρ₀ρ hη h₁ hΓ hSpace' hc hερ hGram
  obtain ⟨Eread,hEread,hRead⟩ := hColdRead ⟨κ,hκ⟩ hκRead' s ρ η c₁ cΓ hρ₁ hη h₁ hΓ
  let K := max 1 (max L₀ (max Eread (Eread/cT)))
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hKL : L₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKE : Eread ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hKT : Eread ≤ cT*K := by
    have h : Eread/cT ≤ K :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rwa [div_le_iff₀ hcT, mul_comm] at h
  refine ⟨K, M, hK₁, hM.le, ?_⟩
  intro Cd cd hCd hcd hcdq
  have hCd₀ : 0 < Cd := (mul_pos hK hB).trans_le hCd
  let e := e₀
  let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
  let L := 6*(2*ρ)^2+(2*ρ)^4
  let N := max 1 (A+L*M)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hAL : 0 ≤ A+L*M := by dsimp only [A,L]; positivity
  let r := min 1 (min ((min (c₀*e) (e^2))/E) (min (b*s.val/M) (min (X/N) (1/N^2))))
  have hr : 0 < r := lt_min one_pos (lt_min (div_pos (lt_min (mul_pos hc₀ he₀) (by positivity)) hE)
    (lt_min (div_pos (mul_pos P.hb s.property) hM) (lt_min (div_pos hX hN) (by positivity))))
  have hEventually := (tendsto_order.1 (firstBulkRate_tendsto_zero Cd cd hcd)).2
    (min (K*r) eN) (lt_min (mul_pos hK hr) heN)
  filter_upwards [hMarked, hOuter, hSigned, hEventually, eventually_ge_atTop (0 : ℝ)] with
    β hMarkedβ hOuterβ hSignedβ hδSmall hβ₀
  intro hβ ξ i sites Q c' δ
  have hδ : 0 < δ := by dsimp only [δ, coefficientRgMovingScale]; positivity
  have hδr : δ ≤ K*r := hδSmall.le.trans (min_le_left _ _)
  have hδN : δ ≤ eN := hδSmall.le.trans (min_le_right _ _)
  let d := δ/K
  have hd : 0 < d := div_pos hδ hK
  have hdK : K*d = δ := by dsimp only [d]; field_simp
  have hle : d ≤ r := (div_le_iff₀ hK).mpr (by rw [mul_comm]; exact hδr)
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
  have hMarkLevel : coefficientRgMovingScale Bmark qmark β ≤ d := by
    rw [le_div_iff₀ hK]
    dsimp only [δ, coefficientRgMovingScale]
    have hPower : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ₀ _
    have hExp : Real.exp (-qmark * Real.rpow β (2/5)) ≤ Real.exp (-cd * Real.rpow β (2/5)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hcdq hPower])
    calc Bmark * Real.exp (-qmark * Real.rpow β (2/5)) * K
        = (K*Bmark) * Real.exp (-qmark * Real.rpow β (2/5)) := by ring
      _ ≤ Cd * Real.exp (-cd * Real.rpow β (2/5)) :=
        mul_le_mul hCd hExp (Real.exp_pos _).le hCd₀.le
  have hMark (y : DressedSourceParameter s.val b) : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤
        ENNReal.ofReal d :=
    (hMarkedβ hβ ξ i y sites).trans (ENNReal.ofReal_le_ofReal hMarkLevel)
  have hOuterBound (y : DressedSourceParameter s.val b) :
      (physicalT2OuterInput Q P i y sites a c ((hMark y).trans_lt ENNReal.ofReal_lt_top)).normAt
        (2*κ) (4*ρ) s.val ≤ ENNReal.ofReal X := by
    have hWidth : 2*(2*κ)*Real.sqrt s.val + η ≤ a.val := by
      rw [show 2*(2*κ) = 4*κ by ring]
      exact hSpace'
    obtain ⟨hp,hK,hU⟩ := hOuterβ Q P.packingSize (P.packing i) sites (P.K i) y (P.O i y)
      a (congrArg Subtype.val (P.chart i y).1) hWidth (hMarkedβ hβ ξ i y sites)
    change (coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
        (movingNativeScale (P.O i y).shell.dStar) (P.O i y).shell.p hp hK).toJetKernel
      (P.O i y).shell.dStar.val y.val).normAt (2*κ) (4*ρ) s.val ≤ _
    have hOScale : (P.O i y).shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
    rw [hOScale]
    exact hU
  obtain ⟨y,x,hy,hLinear,_,hV,hH,hForward,hInit,_,_⟩ := hMatch i Q sites e d X he₀ le_rfl hd
    hd₁ hX.le hECold hBall hSmall hStrong hNBranch hMark
    (fun I => hSignedβ hβ ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β) Q i sites I)
    hOuterBound (hShrink i)
  have hyNorm : ‖y.val‖ ≤ M*d := (physicalChartParameter_norm_le_chartNorm y.val).trans hy
  obtain ⟨_, hTrim, ht, _⟩ := hRead Q P i y sites ε a c hs₁ hSpace' hc hρ₂ hGram
    M d hM.le hd.le hyNorm hStrong hNBranch (hShrink i y) (hMark y)
  let G := physicalNativeShellChart (movingNativeChart (P.O i y))
  have hScale : 0 ≤ infraredScale G.shell 0 :=
    (div_pos G.shell.dStar.property (by positivity)).le
  have hxδ : ‖x‖ ≤ δ := hLinear.trans (by rw [← hdK]; exact mul_le_mul_of_nonneg_right hKL hd.le)
  have htδ := ht.trans (show Eread*d ≤ δ by rw [← hdK]; exact mul_le_mul_of_nonneg_right hKE hd.le)
  have hTrimδ := hTrim.trans (ENNReal.ofReal_le_ofReal (show Eread*d ≤ cT*δ by
    rw [← hdK, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKT hd.le))
  have hTrimT := ((JetKernel.normAt_le_of_spatialWeight_le _ hScale hκTκ).trans
    (JetKernel.normAt_le_of_degreeWeight_le _ hScale (zero_le_one.trans hρT) hρTρ)).trans hTrimδ
  obtain ⟨κF, ρF, O, hCausal, hSame, hBounds, hβeq⟩ :=
    hNative W s b P hsN i y _ x δ hδ hδN hxδ htδ hTrimT hH hForward hInit
  have hyδ : ‖y.val‖ ≤ M*δ := hyNorm.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hK).mpr (le_mul_of_one_le_right hδ.le hK₁)) hM.le)
  exact ⟨y, hyδ, (hMark y).trans_lt ENNReal.ofReal_lt_top, κF, ρF, O, hCausal, hV, hSame,
    hBounds, hβeq⟩

end TiltedIsing.Impl.RG.Packet3
