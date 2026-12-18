-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorTwoWeightPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorWorkingBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorRunningShells
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorSharedDictionary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompensationEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorEndpointSectors
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceCaps
import Mathlib.Tactic

/-! # Incoming budgets on every original parameter of the supplied packet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Lozenge Weak51 PhysicalT3Successor
open scoped ENNReal NNReal Topology

local instance historyBudgetOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The field, Gaussian and ordered-source controls of the chosen bulk history.
The shell and Gaussian fields use the budget at the incoming depth. -/
structure IncomingHistoryControls (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (K : PosWord → Raw) (κ ρ c₁ cΓ cP η ε : ℝ) : Prop where
  shell (j : ℕ) : IncomingBudget A V K κ ρ c₁ cΓ η ε j → BulkShellControlAt A V κ c₁ cΓ cP j
  gaussian {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (selected : Fin 2 → Fin G.modes) (j : ℕ) :
    (physicalKernelGrid G A).IsPhysicalT2Nearest selected →
    IncomingBudget A V K κ ρ c₁ cΓ η ε j → GaussianAt G A V selected j
  covariant (j : ℕ) : PhysicalT2SourceCovariant A.shell.p (sourceInput A V K j)

/-- The fixed compensation cap pays both depth-two preparations. Export
the working Gram reserve and admit the geometry for later field and Gaussian
steps before selecting the original supplied member. -/
theorem physicalT3_incomingBudgets_and_controls_of_fixedCompensationCap
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hsupport : 0 < support) :
    ∃ (cap κCap bCap ρ c₁ cΓ cP η εHist : ℝ) (ε : ConditionalRGDegreeParameter),
      0 < cap ∧ 0 < κCap ∧ 0 < bCap ∧ 0 < ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < cP ∧ 0 < η ∧ 0 < εHist ∧ 4*(Real.sqrt cΓ/ρ) ≤ 1/4 ∧
    ∀ κOut : ℝ, 0 < κOut → κOut ≤ κCap →
    ∃ κ > 0, κ ≤ κOut ∧
    ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ cap → b ≤ bCap →
    ∀ (a : {x : ℝ // 0 < x}) (B q : ℝ), 0 ≤ B → 0 < q →
      2*κOut*Real.sqrt s.val < a.val →
    ∀ (σ : ℝ≥0) (Bm : ℝ≥0∞), 0 < σ → Bm < ⊤ →
    ∀ᶠ β : ℝ in atTop, ∀
      {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {hβ : β ∈ D.betaRange}
      {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
      firstBulkSourceMarkedNorm w a c 0 ≤ ENNReal.ofReal (B*Real.exp (-q*Real.rpow β (2/5))) →
      firstBulkSourceMarkedNorm w a c σ ≤ Bm →
      ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
        let O := P.O i y
        let A := movingNativeChart O
        let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
        let K : PosWord → Raw := fun e => physicalT2CorrectedSource Q P i y sites a c hw (e.1::e.2)
        (∀ j ≤ 2, IncomingBudget A V K κ ρ c₁ cΓ η εHist j) ∧
        RunningShellControls A V κ c₁ cΓ cP η ∧
        (∀ j ≤ 2, BulkShellControlAt A V κ c₁ cΓ cP j) ∧ BulkDictionaryThrough A V K 2 ∧
        IncomingHistoryControls A V K κ ρ c₁ cΓ cP η εHist := by
  obtain ⟨S₀,κ₀,Ci,Cg,Cp,_,_,_,hS₀,hκ₀,hCi,hCg,_,_,_,_,hOuter⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hsupport
  obtain ⟨S₁,η₁,κ₁,c₁,cΓ,cP,hS₁,hη₁,hκ₁,hc₁,hcΓ,hcP,hShell⟩ :=
    runningShellControls_of_history_on_member support hsupport
  obtain ⟨S₂,η₂,r,K,M,hS₂,hη₂,hη96,hr,hK,hM,hRef⟩ :=
    physicalT2_referenceMagnitude_of_member support hsupport
  obtain ⟨SF,ηF,εHist,hSF,hηF,hηFsmall,hεHist,hField⟩ := fieldUnitsAt_of_member support hsupport
  obtain ⟨SG,hSG,hGaussian⟩ := gaussianAt_of_caps support hsupport
  obtain ⟨SE,κE,ciE,cgE,hSE,hκE,hciE,hcgE,hEndpoint⟩ :=
    physicalT3_nativeEndpoint_split_of_fixedCompensationCap W support hsupport
  obtain ⟨κB,hκB,hBudgets⟩ := incomingBudget_through_two_of_preparedNorms
  let η := min η₁ (min η₂ ηF)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hηF)
  have hη₁' : η ≤ η₁ := min_le_left _ _
  have hη₂' : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hηF' : η ≤ ηF := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := 1024*(Real.sqrt cΓ+Real.sqrt Cg+Real.sqrt cgE)+64
  have hρ' : 1 ≤ ρ := by dsimp [ρ]; linarith [Real.sqrt_nonneg cΓ,Real.sqrt_nonneg Cg,Real.sqrt_nonneg cgE]
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ'
  have hGram : 4*(Real.sqrt cΓ/(ρ/64)) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρ/64)]
    dsimp [ρ]
    linarith only [Real.sqrt_nonneg Cg,Real.sqrt_nonneg cgE]
  have hGram₁ : 4*(Real.sqrt cΓ/ρ) ≤ 1/4 := by
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (by positivity : 0 < ρ/64) (by linarith only [hρ])) (by norm_num)).trans hGram
  have hGram₀ : Real.sqrt Cg/ρ ≤ 1/100 := by
    apply (div_le_iff₀ hρ).mpr
    dsimp [ρ]
    linarith only [Real.sqrt_nonneg cΓ,Real.sqrt_nonneg Cg,Real.sqrt_nonneg cgE]
  have hGramE : Real.sqrt cgE/(2*ρ) ≤ 1/100 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*ρ)).mpr
    dsimp [ρ]
    linarith only [Real.sqrt_nonneg cΓ,Real.sqrt_nonneg Cg,Real.sqrt_nonneg cgE]
  have hResE : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cgE/(2*ρ)) ≤ 1 := by
    have h := jetSharp_normalization_reserve (1 : ℂ) (by simp)
    simp only [norm_one,mul_one] at h
    linarith only [h,hGramE]
  obtain ⟨κT,hκT,hOrd⟩ := physicalT3_ordinaryThroughTwo_of_twoWeightEndpoint
    hc₁ hcΓ hK hM.le hη (hη₂'.trans hη96) hεHist hr ρ hρ' hGram₁
  let κF := min κT (min κE κ₁/4)
  have hκF : 0 < κF := lt_min hκT (div_pos (lt_min hκE hκ₁) (by norm_num))
  have hFour : 4*κF ≤ min κE κ₁ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (min_le_right _ _)
  obtain ⟨dF,hdF,hOrd⟩ := hOrd κF hκF (min_le_left _ _)
  let ε : ConditionalRGDegreeParameter :=
    ⟨(2*ρ+1)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith only [hρ])⟩
  have hρε : 2*ρ ≤ ε.val⁻¹ := by simp [ε]
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let CE := 4*jetKernelOneStepSelfConstant*(Real.sqrt cgE/(2*ρ))^2
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  let dComp := min (cgE/(2*ciE)) (dF/(6+CE))
  have hdComp : 0 < dComp := by dsimp [dComp]; positivity
  obtain ⟨bE,hbE,hEndpoint⟩ := hEndpoint (2*ρ) (by positivity) hResE ε hρε dComp hdComp (min_le_left _ _)
  let x₀ := Cg/(4*Ci)
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hRoot : 1 / Real.sqrt 2 ≤ (3/4 : ℝ) := by
    have h : (4/3 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    linarith only [h]
  have hSmall : (Ci/Cg)*x₀ ≤ 1/4 := by
    apply le_of_eq
    dsimp only [x₀]
    field_simp [ne_of_gt hCi,ne_of_gt hCg]
  let bCap := min bE (x₀/(2*(6*ρ^2+ρ^4)))
  have hbCap : 0 < bCap := lt_min hbE (by positivity)
  let budgetCap := min (min S₀ S₁) (min (min S₂ SF) (min SE (min 1 (((4*ρ)⁻¹)^2))))
  let cap := min budgetCap SG
  have hcap : 0 < cap := by dsimp [cap]; positivity
  refine ⟨cap,min κ₀ κE,bCap,ρ/64,c₁,cΓ,cP,η,εHist,ε,hcap,lt_min hκ₀ hκE,hbCap,
    by positivity,hc₁,hcΓ,hcP,hη,hεHist,hGram,?_⟩
  intro κOut hκOut hκOutCap
  let κ := min (min κF κB) (κOut/4)
  have hκ : 0 < κ := lt_min (lt_min hκF hκB) (div_pos hκOut (by norm_num))
  have hκle : κ ≤ κF := (min_le_left _ _).trans (min_le_left _ _)
  have hFourW : 4*κ ≤ κOut := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (min_le_right _ _)
  have hκOut' : κ ≤ κOut := (show κ ≤ 4*κ by linarith only [hκ]).trans hFourW
  have hκ₁' : κ ≤ κ₁ := hκle.trans ((show κF ≤ 4*κF by linarith only [hκF]).trans
    (hFour.trans (min_le_right _ _)))
  obtain ⟨dW,hdW,hOrd⟩ := hOrd κ hκ hκle
  let dCold := min (cgE/(2*ciE)) (dW/(8+CE))
  have hdCold : 0 < dCold := by dsimp [dCold]; positivity
  refine ⟨κ,hκ,hκOut',?_⟩
  intro s b P hs hb a B q hB hq ha σ Bm hσ hBm
  have hsG : s.val ≤ SG := hs.trans (min_le_right _ _)
  have hs : s.val ≤ budgetCap := hs.trans (min_le_left _ _)
  have hs₀ : s.val ≤ S₀ := (hs.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hs₁ : s.val ≤ S₁ := (hs.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hs₂ : s.val ≤ S₂ := (hs.trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsF : s.val ≤ SF := (hs.trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsE' : s.val ≤ min SE (min 1 (((4*ρ)⁻¹)^2)) :=
    (hs.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsOne : s.val ≤ 1 := (hsE'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsDeg : s.val ≤ ((4*ρ)⁻¹)^2 := (hsE'.trans (min_le_right _ _)).trans (min_le_right _ _)
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val,div_pos (by norm_num) ε.property.1⟩
  have hc₀ : 4/ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hc₁' : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  have hρc : ρ ≤ ε.val⁻¹ := (show ρ ≤ 2*ρ by linarith only [hρ]).trans hρε
  have hComp : (6*ρ^2+ρ^4)*(b*s.val) ≤ x₀/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(6*ρ^2+ρ^4) by positivity)).mp
      (hb.trans (min_le_right _ _))
    have hh := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right P.hb.le hsOne)
      (show 0 ≤ 6*ρ^2+ρ^4 by positivity)
    nlinarith only [h,hh]
  have hDegree : 2*ρ*Real.sqrt s.val / min 1 c.val < 1 := by
    rw [min_eq_left hc₁',div_one]
    have h := Real.sqrt_le_sqrt hsDeg
    rw [Real.sqrt_sq (by positivity)] at h
    have hh : Real.sqrt s.val ≤ 1/(4*ρ) := by simpa only [one_div] using h
    have hBound := (le_div_iff₀ (by positivity : 0 < 4*ρ)).mp hh
    linarith only [hBound]
  have hSpatial : κ*Real.sqrt s.val ≤ a.val := by
    have hh := mul_le_mul_of_nonneg_right hκOut' (Real.sqrt_nonneg s.val)
    nlinarith only [ha,hh,mul_nonneg hκOut.le (Real.sqrt_nonneg s.val)]
  let margin := a.val-2*κOut*Real.sqrt s.val
  have hMargin : 0 < margin := sub_pos.mpr ha
  have hCold := physicalVacuumFirstChange_outerNormCap_of_markedNorm ε ⟨κOut,hκOut⟩ c
    s.val b margin ρ x₀ B q s.property hsOne P.hb.le hMargin hρ.le hρc hc₀ hx₀ hB hq hComp
  have hEndpoint := hEndpoint κOut hκOut (hκOutCap.trans (min_le_right _ _))
    dCold hdCold (min_le_left _ _) s b P (hsE'.trans (min_le_left _ _))
    (hb.trans (min_le_left _ _)) a B q hB hq ha
  as_aux_lemma =>
    filter_upwards [hCold,hEndpoint] with β hCold hEndpoint
    intro Ξ hΞ D hβ ξ hξ Q i y sites c' w hColdMarked hMarked
    have hw := hColdMarked.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hw,?_⟩
    intro O A V K₀
    let Dₙ := physicalNativeShellChart A
    let t := infraredScale Dₙ.shell
    have ht₀ : 0 < t 0 := div_pos Dₙ.shell.dStar.property (by positivity)
    obtain ⟨_,J,L,hV,hJ,hL⟩ := hEndpoint Q i y sites hColdMarked
    have hW (z : ℝ) : Real.sqrt 2*(Real.sqrt 2*z) = 2*z := by
      rw [← mul_assoc,Real.mul_self_sqrt (by norm_num)]
    have hWeight (z : ℝ) : 2*(Real.sqrt 2*(Real.sqrt 2*z)) = 4*z := by rw [hW]; ring
    have hFixed : (6+CE)*dComp ≤ dF := by
      rw [mul_comm]
      exact (le_div_iff₀ (show 0 < 6+CE by positivity)).mp (min_le_right _ _)
    have hWorking : (8+CE)*dCold ≤ dW := by
      rw [mul_comm]
      exact (le_div_iff₀ (show 0 < 8+CE by positivity)).mp (min_le_right _ _)
    have hEnd : TwoWeightKernelBound V (2*(Real.sqrt 2*(Real.sqrt 2*κF)))
        (2*(Real.sqrt 2*(Real.sqrt 2*κ))) (2*ρ) (t 0) dF dW := by
      simp only [hWeight]
      exact ⟨J,L,hV,((J.normAt_le_of_spatialWeight_le ht₀.le (hFour.trans (min_le_left _ _))).trans hJ).trans
        (ENNReal.ofReal_le_ofReal hFixed),
        ((L.normAt_le_of_spatialWeight_le ht₀.le hFourW).trans hL).trans
          (ENNReal.ofReal_le_ofReal hWorking)⟩
    obtain ⟨hUnit,hRef⟩ := hRef W s b P hs₂ i y
    have hHistory (j : ℕ) (hRat : ∀ a, ‖((PhysicalT2BulkHistory.state A V j).1 a).2‖ ≤ η) :=
      fun v hv hle => hShell P hs₁ i y V j v hv hle (fun a => (hRat a).trans hη₁')
    have hWCap : Real.sqrt 2*(Real.sqrt 2*κF) ≤ κ₁ := by
      rw [hW]
      exact (show 2*κF ≤ 4*κF by linarith only [hκF]).trans (hFour.trans (min_le_right _ _))
    obtain ⟨hDiv,hOrd⟩ := hOrd A V dF dW hdF.le le_rfl hdW.le le_rfl hUnit
      (fun j _ hRat => (hHistory j hRat _ (by positivity) hWCap).1)
      (fun j l z e he her hl hz => hRef j l z e he her hl (fun a => (hz a).trans hη₂')) hEnd
    have hOuterScale : O.shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
    have hSo : infraredScale O.shell 0 = s.val := by simp [infraredScale,hOuterScale]
    obtain ⟨hp,hK',hNorm⟩ := hCold Q P.packingSize (P.packing i) sites (P.K i) y O a hOuterScale
      (by dsimp [margin]; linarith) hColdMarked
    let V₀ := physicalT2OuterInput Q P i y sites a c hw
    have hV₀ : V₀.normAt κOut ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x₀ := by
      rw [hSo]
      change (coefficientRgCompensatedInitialInteraction (movingFirstStepPhysicalInteraction
        Q P.packingSize (P.packing i) (P.K i) y sites a c (movingNativeScale O.shell.dStar)
        O.shell.p hp hK').toJetKernel O.shell.dStar.val y.val).normAt κOut ρ s.val ≤ _
      rw [hOuterScale]
      exact hNorm
    obtain ⟨⟨⟨G₀⟩,hPoint⟩,_⟩ := hOuter i.val (P.fast i) rfl (P.support_eq i).le hs₀ y O (P.chart i y)
    have hκ₀' := hκOut'.trans (hκOutCap.trans (min_le_left _ _))
    have hOuterNorm := (V₀.normAt_le_of_spatialWeight_le (hSo.symm ▸ s.property.le) hκOut').trans hV₀
    obtain ⟨hCov,hSector⟩ := initialSourceSectors_of_outerCaps Q P i y sites a c σ hσ Bm hBm
      hρ hx₀ hw hMarked (G₀.shrinkSpatialExponent hκ.le hκ₀')
      (physicalT2_pointwise_shrink _ hκ₀' hPoint) (hSo.symm ▸ hSpatial) (hSo.symm ▸ hsOne)
      hOuterNorm (by linarith only [hRoot,hGram₀]) (by linarith only [hRoot,hGram₀])
      (hSo.symm ▸ hDegree) hSmall
    have hRunning (j : ℕ) (hj : j ≤ 2) :=
      hHistory j (fun a => ((hOrd j hj).1 a).1) κ hκ.le hκ₁'
    have hDen (j : ℕ) (hj : j < 2) : 1/2 ≤ ‖PhysicalT2BulkHistory.divisor A V j‖ := by
      have h := norm_one_add_ge (x := PhysicalT2BulkHistory.divisor A V j-1)
      rw [add_comm 1,sub_add_cancel] at h
      have hh := hDiv j hj
      change ‖PhysicalT2BulkHistory.divisor A V j-1‖ ≤ 1/96 at hh
      linarith only [h,hh]
    have hIncoming : ∀ j ≤ 2, IncomingBudget A V K₀ κ (ρ/64) c₁ cΓ η εHist j := by
      refine hBudgets A V K₀ hκ ((min_le_left _ _).trans (min_le_right _ _)) hρ hc₁.le hcΓ
        (cP := cP) ?_ (fun j hj => Classical.choice (hRunning j (by omega)).2) hDen ?_ hCov ?_
      · intro j hj
        change Real.sqrt cΓ / (ρ/(8 : ℝ)^j) ≤ 1/8
        have hPow : (8 : ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
        rw [div_le_iff₀ (div_pos hρ (by positivity)), ← mul_div_assoc]
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8^j)).mpr
        have hh := mul_le_mul_of_nonneg_left hPow (Real.sqrt_nonneg cΓ)
        dsimp [ρ]
        nlinarith only [hh,Real.sqrt_nonneg cΓ,Real.sqrt_nonneg Cg,Real.sqrt_nonneg cgE]
      · intro j hj
        obtain ⟨hHist,hN,hI,x,hx,hSmall',hN',hI'⟩ := hOrd j hj
        have ht : 0 < t j := div_pos Dₙ.shell.dStar.property (by positivity)
        have hMono (U : JetKernel A.shell.p) : U.normAt κ (ρ/8^j) (t j) ≤ U.normAt κ ρ (t j) :=
          physicalT2_normAt_degree_mono U κ (by positivity)
            (div_le_self hρ.le (one_le_pow₀ (by norm_num))) ht
        exact ⟨hHist,(hMono _).trans_lt hN,(hMono _).trans_lt hI,x,hx,hSmall',
          (hMono _).trans_lt hN',(hMono _).trans hI'⟩
      · intro m hm typ
        change Summable (correctionSectorRow (sourceInput A V K₀ 0) typ κ (ρ/(8 : ℝ)^0)
          (infraredScale A.shell 0))
        rw [pow_zero,div_one]
        exact hSector typ
    have hControls (j : ℕ) (hIn : IncomingBudget A V K₀ κ (ρ/64) c₁ cΓ η εHist j) :
        BulkShellControlAt A V κ c₁ cΓ cP j := by
      obtain ⟨hBounds,hPair⟩ := hHistory j (fun a => (hIn.1 a).1) κ hκ.le hκ₁'
      obtain ⟨hUnits,hDiv'⟩ := hField W s b P hsF i y j V
        (fun a => ⟨((hIn.1 a).1.trans hηF'), (hIn.1 a).2⟩)
      exact ⟨hBounds,hPair,hUnits,hDiv'⟩
    have hControlsTwo (j : ℕ) (hj : j ≤ 2) := hControls j (hIncoming j hj)
    refine ⟨hIncoming, (fun j hRat => hHistory j hRat κ hκ.le hκ₁'), hControlsTwo,
      bulkDictionary_of_budgets_and_shellControls A V K₀ 2 hκ (by positivity) hc₁.le hcΓ
        hGram hIncoming hControlsTwo, ⟨hControls, ?_, ?_⟩⟩
    · intro T G selected j hSelected hIn
      apply hGaussian W s b P hsG i y G j V ?_ selected hSelected
      intro k
      refine Fin.lastCases ?_ (fun t => ?_) k
      · have hDiv := (hControls j hIn).2.2.2
        change ‖1 + KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1 - 1‖ ≤ 1/96 at hDiv
        rw [add_sub_cancel_left] at hDiv
        exact hDiv.trans (by norm_num)
      · change ‖(((physicalKernelChart A false).referenceAdvance (physicalT2ReferenceScalar A)
            (PhysicalT2BulkHistory.state A V j)).1 t.castSucc).2‖ ≤ 1/4
        rw [KernelChart.referenceAdvance_castSucc]
        exact ((hIn.1 t).1.trans (hηF'.trans hηFsmall)).trans (by norm_num)
    · intro j
      induction j with
      | zero => exact hCov
      | succ j ih => exact sourceInput_covariant_succ A V K₀ j ih

end TiltedIsing.Impl.RG.Packet3
