-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2JointPeriodization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2UniformF54
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Uniform source budgets on a supplied pressure-bearing member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Filter Weak51
open scoped ENNReal NNReal Topology

local instance physicalT2SourceCapsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem physicalT2_normAt_degree_mono {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ : ℝ) {ρ ρ' s : ℝ} (hρ : 0 ≤ ρ') (h : ρ' ≤ ρ) (hs : 0 < s) :
    K.normAt κ ρ' s ≤ K.normAt κ ρ s := by
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro k
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ h _) (by positivity))) le_rfl

private theorem physicalT2_pointwise_shrink
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ κ' s Cp : ℝ}
    (hκ : κ ≤ κ')
    (h : ∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ' s (u.2-v.2) ≤
      Cp * s^(1+(u.1.2.order+v.1.2.order))) :
    ∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ s (u.2-v.2) ≤
      Cp * s^(1+(u.1.2.order+v.1.2.order)) := by
  intro u v
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ
    (Real.sqrt_nonneg _))) (norm_nonneg _)).trans (h u v)

/-- The compensated outer packet bounds the joint position and root
sums on both physical native shells. The same pressure-bearing
member and its positive-radius marked budget supply the initial words. -/
theorem physicalT2_sourceMass_on_suppliedPacket (F : Family)
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hsupport : 0 < support) :
    ∃ (cap bCap κOut : ℝ) (ε : ConditionalRGDegreeParameter),
      0 < cap ∧ 0 < bCap ∧ 0 < κOut ∧
      ∀ (s : {u : ℝ // 0 < u}) (b : ℝ) (P : VacuumPacketOneMember W support s b)
        (_pressure : VacuumPacketOneOuterPressure P ε), s.val ≤ cap → b ≤ bCap →
      ∀ (a : {u : ℝ // 0 < u}) (B q : ℝ), 0 ≤ B → 0 < q →
      2*κOut*Real.sqrt s.val < a.val →
      ∀ (σ : ℝ≥0) (Bm : ℝ≥0∞), 0 < σ → Bm < ⊤ →
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : F.K),
        let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
          let c : {u : ℝ // 0 < u} := ⟨16/ε.val,div_pos (by norm_num) ε.property.1⟩
          let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
          firstBulkSourceMarkedNorm w a c 0 ≤ ENNReal.ofReal (B*Real.exp (-q*Real.rpow β (2/5))) →
          firstBulkSourceMarkedNorm w a c σ ≤ Bm →
          ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
          let O := P.O i y
          let A := movingNativeChart O
          let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
          let R : PosWord → Raw := fun e => physicalT2CorrectedSource Q P i y sites a c hw (e.1::e.2)
          let C := physicalKernelChart A false
          let u := PhysicalT2BulkHistory.state A V
          let carry := C.measuredSource u R (fun _ _ _ => 0)
          let U j := C.sourceInput (u j) (carry j).1 (carry j).2
          ‖KernelChart.z (u 1).1‖ ≤ 1/4 ∧
          ∀ j < 2, ∀ (Γ : AddSubgroup Pt) (k : ℕ) (e : Fin (k+1) → CoefficientRgEdge),
            let Y := (i : Fin k) → {f : CoefficientRgEdge //
              f.2 = (e i.succ).2 ∧ anchor f - anchor (e i.succ) ∈ Γ}
            ∀ d (a : Fin (d+2) → JetLeg), Summable
              (fun z : (OrderedFieldRoot × Y) × (Fin (d+2) → Pt) =>
                ‖orderedFieldRoot (C.pair (u j).1) (U j)
                  (e 0 :: List.ofFn (fun i => (z.1.2 i).val)) z.1.1 (d+2) a z.2‖) := by
  obtain ⟨S₀,κOut,Ci₀,Cg₀,Cp₀,_,_,_,hS₀,hκOut,hCi₀,hCg₀,hCp₀,_,_,_,hOuter⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hsupport
  obtain ⟨S₁,η₁,κ₁,Ci,Cg,Cp,hS₁,hη₁,hκ₁,hCi,hCg,hCp,hShell⟩ :=
    physicalT2_runningPairingBudgets_of_supportBound support hsupport
  obtain ⟨S₂,η₂,r,K,M,hS₂,hη₂,hη96,hr,hK,hM,hRef⟩ :=
    physicalT2_referenceMagnitude_of_member support hsupport
  obtain ⟨κF,hκF,hF54⟩ := physicalT2_uniformF54_mass_finite
  let ρ := 100*(Real.sqrt Cg₀ + Real.sqrt Cg) + 8
  have hρ₁ : 1 ≤ ρ := by unfold ρ; linarith only [Real.sqrt_nonneg Cg₀,Real.sqrt_nonneg Cg]
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  let L := K * 24 * ρ⁻¹^4
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨κT,hκT,hSecond⟩ := physicalT2_secondOrdinaryMass_of_firstShell
    (c₁ := Ci) (cΓ := Cg) hL.le hM.le
  let κ := min (min κF κT) (min κOut κ₁ / Real.sqrt 2)
  have hR₂ : 0 < Real.sqrt 2 := by positivity
  have hκ : 0 < κ := lt_min (lt_min hκF hκT) (div_pos (lt_min hκOut hκ₁) hR₂)
  let θ := Real.sqrt 2 * κ
  have hκθ : κ ≤ θ :=
    le_mul_of_one_le_left hκ.le (Real.one_le_sqrt.mpr (by norm_num))
  have hθ : θ ≤ min κOut κ₁ := by
    change Real.sqrt 2 * κ ≤ min κOut κ₁
    rw [mul_comm]
    exact (le_div_iff₀ hR₂).mp (min_le_right _ _)
  obtain ⟨CMass,hCMass,hSecond⟩ := hSecond κ hκ
    ((min_le_left _ _).trans (min_le_right _ _)) ρ hρ₁
  let Eo := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt Cg₀ / ρ)^2
  have hEo : 0 < Eo := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [h]
    unfold Eo
    positivity
  let x₁ := Cg/(4*Ci)
  have hx₁ : 0 < x₁ := by unfold x₁; positivity
  let x := min (Cg₀/(4*Ci₀)) (min (Cg/(160*Ci))
    (min (r/(24*ρ⁻¹^4*Eo)) (min (min η₁ η₂/(L*Eo)) (x₁/(2*CMass*Eo)))))
  have hx : 0 < x := by
    unfold x
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (div_pos (lt_min hη₁ hη₂) (by positivity)) (by positivity))))
  have hx₀ : (Ci₀/Cg₀)*x ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
    field_simp
  have hxSmall : 2*(Ci/Cg)*(40*x) < 1 := by
    have hxx : x ≤ Cg/(160*Ci) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      _ ≤ 2*(Ci/Cg)*(40*(Cg/(160*Ci))) := by gcongr
      _ < 1 := by field_simp; nlinarith only [hCi]
  have hxSmall₁ : 2*(Ci/Cg)*x₁ < 1 := by unfold x₁; field_simp; nlinarith
  have hCQ : 24*ρ⁻¹^4*(Eo*x) ≤ r := by
    have hh : x ≤ r/(24*ρ⁻¹^4*Eo) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := (le_div_iff₀ (by positivity : 0 < 24*ρ⁻¹^4*Eo)).mp hh
    exact (show 24*ρ⁻¹^4*(Eo*x) = x*(24*ρ⁻¹^4*Eo) by ring).trans_le h
  have hX ηLoss : ηLoss = L*(Eo*x) → ηLoss ≤ min η₁ η₂ := by
    intro he
    have hh : x ≤ min η₁ η₂/(L*Eo) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have h := (le_div_iff₀ (by positivity : 0 < L*Eo)).mp hh
    rw [he,show L*(Eo*x) = x*(L*Eo) by ring]
    exact h
  have hX₁ : CMass*(Eo*x) < x₁ := by
    have hh : x ≤ x₁/(2*CMass*Eo) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have h := (le_div_iff₀ (by positivity : 0 < 2*CMass*Eo)).mp hh
    calc
      _ = x*(2*CMass*Eo)/2 := by ring
      _ ≤ x₁/2 := div_le_div_of_nonneg_right h (by norm_num)
      _ < x₁ := by linarith only [hx₁]
  let ε : ConditionalRGDegreeParameter :=
    ⟨(ρ+1)⁻¹, inv_pos.mpr (by linarith only [hρ]), inv_lt_one_of_one_lt₀ (by linarith only [hρ])⟩
  let bCap := x/(2*(6*ρ^2+ρ^4))
  let cap := min (min S₀ S₁) (min S₂ (min 1 (((4*ρ)⁻¹)^2)))
  have hcap : 0 < cap := by unfold cap; positivity
  refine ⟨cap,bCap,κOut,ε,hcap,by unfold bCap; positivity,hκOut,?_⟩
  intro s b P pressure hCap hb a B q hB hq ha σ Bm hσ hBm
  let c : {u : ℝ // 0 < u} := ⟨16/ε.val,div_pos (by norm_num) ε.property.1⟩
  have hρε : ρ ≤ ε.val⁻¹ := by dsimp [ε]; rw [inv_inv]; exact le_add_of_nonneg_right zero_le_one
  have hc : 4/ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hc₁ : 1 ≤ c.val := by
    apply (le_div_iff₀ ε.property.1).mpr
    linarith only [ε.property.2]
  have hs₁ : s.val ≤ 1 := (hCap.trans (min_le_right _ _)).trans
    ((min_le_right S₂ _).trans (min_le_left (1 : ℝ) (((4*ρ)⁻¹)^2)))
  have hComp : (6*ρ^2+ρ^4)*(b*s.val) ≤ x/2 := by
    let d := 6*ρ^2+ρ^4
    have hd : 0 < d := by unfold d; positivity
    have hb' : b*(2*d) ≤ x := (le_div_iff₀ (mul_pos (by norm_num) hd)).mp hb
    calc
      _ ≤ d*b := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right P.hb.le hs₁) hd.le
      _ = b*(2*d)/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hb' (by norm_num)
  let η := a.val-2*κOut*Real.sqrt s.val
  have hη : 0 < η := sub_pos.mpr ha
  have hCold := physicalVacuumFirstChange_outerNormCap_of_markedNorm ε ⟨κOut,hκOut⟩ c
    s.val b η ρ x B q s.property hs₁ P.hb.le hη hρ.le hρε hc hx hB hq hComp
  filter_upwards [hCold] with β hCold
  intro D hβ ξ Q i y sites c' w hw₀ hwσ
  have hw : firstBulkSourceMarkedNorm w a c' 0 < ⊤ := hw₀.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hw,?_⟩
  intro O A V R C u carry U
  let V₀ := physicalT2OuterInput Q P i y sites a c hw
  let Dₙ := physicalNativeShellChart A
  let sn := infraredScale C.shell 0
  let tn := infraredScale C.shell 1
  have hSize : O.shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
  have hSo : infraredScale O.shell 0 = s.val := by simp [infraredScale,hSize]
  obtain ⟨hp,hK₀,hNorm⟩ := hCold Q P.packingSize (P.packing i) sites (P.K i) y O a hSize
    (by rw [show 2*κOut*Real.sqrt s.val + η = a.val by unfold η; ring]) hw₀
  have hV₀ : V₀.normAt κOut ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x := by
    rw [hSo]
    change (coefficientRgCompensatedInitialInteraction (movingFirstStepPhysicalInteraction
      Q P.packingSize (P.packing i) (P.K i) y sites a c (movingNativeScale O.shell.dStar)
      O.shell.p hp hK₀).toJetKernel O.shell.dStar.val y.val).normAt κOut ρ s.val ≤ _
    rw [hSize]
    exact hNorm
  obtain ⟨⟨⟨Go⟩,hpo⟩,_⟩ := hOuter i.val (P.fast i) rfl (P.support_eq i).le
    ((hCap.trans (min_le_left _ _)).trans (min_le_left _ _)) y O (P.chart i y)
  have hGramOut : Real.sqrt Cg₀/ρ ≤ 1/100 := by
    apply (div_le_iff₀ hρ).mpr
    unfold ρ
    linarith only [Real.sqrt_nonneg Cg]
  have hGram₈ : Real.sqrt Cg/(ρ/8) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity : 0 < ρ/8)).mpr
    unfold ρ
    linarith only [Real.sqrt_nonneg Cg₀,Real.sqrt_nonneg Cg]
  have hGram : Real.sqrt Cg/ρ ≤ 1/100 := by
    apply (div_le_iff₀ hρ).mpr
    unfold ρ
    linarith only [Real.sqrt_nonneg Cg₀]
  have hsqrt : 1 / Real.sqrt 2 ≤ (3/4 : ℝ) := by
    have ht : (4/3 : ℝ) ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    apply (div_le_iff₀ hR₂).mpr
    linarith only [ht]
  have hUnary : 1/Real.sqrt 2 + Real.sqrt Cg₀/ρ ≤ 4/5 := by linarith only [hsqrt,hGramOut]
  have hBranch : 1/Real.sqrt 2 + 4*(Real.sqrt Cg₀/ρ) ≤ 1 := by linarith only [hsqrt,hGramOut]
  have hOutReserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt Cg₀/ρ) ≤ 1 := by
    have h := jetSharp_normalization_reserve (1 : ℂ) (by simp)
    simp only [norm_one,mul_one] at h
    linarith only [h,hGramOut]
  obtain ⟨he,hR⟩ := physicalNativeUVBulkKernel_roots_of_outerNorm O V₀ Go hρ hOutReserve
    hx.le hV₀ (hx₀.trans (by norm_num))
  have hV : V.normAt κOut ρ sn ≤ ENNReal.ofReal (Eo*x) := by
    have h := (JetKernel.tsum_normAt_le _ _ _ _).trans hR
    rw [he] at h
    exact h
  have hsn : 0 < sn := div_pos C.shell.dStar.property (by positivity)
  have hVθ := (V.normAt_le_of_spatialWeight_le hsn.le (hθ.trans (min_le_left _ _))).trans hV
  have hVκ := (V.normAt_le_of_spatialWeight_le hsn.le hκθ).trans hVθ
  obtain ⟨hUnit,hRef⟩ := hRef W s b P ((hCap.trans (min_le_right _ _)).trans (min_le_left _ _)) i y
  let z := KernelChart.z (u 1).1
  let ζ := PhysicalT2BulkHistory.divisor A V 0
  have hζ' : ζ-1 = z := by change 1+z-1 = z; ring
  have hF : V.FiniteAt κ ρ sn := hVκ.trans_lt ENNReal.ofReal_lt_top
  have hQ (k : Fin 1) : ‖quarticPrefix (u 0).1 k‖ ≤ 24*ρ⁻¹^4*(Eo*x) := by
    have h := hF.localReadout_quartic_bound hκ.le hρ hsn
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVκ
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Eo*x)] at hh
    change ‖(V.localReadout sn).quartic‖ ≤ _
    rw [show 24*ρ⁻¹^4*(Eo*x) = 24*(Eo*x)/ρ^4 by rw [inv_pow]; ring]
    apply (le_div_iff₀ (by positivity : 0 < ρ^4)).mpr
    calc
      _ = ρ^4 * ‖(V.localReadout sn).quartic‖ := mul_comm _ _
      _ ≤ 24*(V.normAt κ ρ sn).toReal := h
      _ ≤ 24*(Eo*x) := by gcongr
  have hz : ‖z‖ ≤ L*(Eo*x) := by
    have hGen : z = physicalT2ReferenceScalar A 0 (quarticPrefix (u 0).1) (ratioPrefix (u 0).1) :=
      KernelChart.referenceAdvance_ratio C _ (u 0)
    rw [hGen]
    have h := hRef 0 _ _ _ (by positivity) hCQ hQ (fun k => by
      change ‖(0 : ℂ)‖ ≤ η₂
      simpa using hη₂.le)
    exact h.trans_eq (by unfold L; ring)
  have hζ96 : ‖ζ-1‖ ≤ 1/96 := by
    rw [hζ']
    exact hz.trans ((hX _ rfl).trans ((min_le_right _ _).trans hη96))
  have hDen : 1/2 ≤ ‖ζ‖ := by
    have h : 1 - ‖ζ-1‖ ≤ ‖1+(ζ-1)‖ := norm_one_add_ge
    rw [add_comm 1,sub_add_cancel] at h
    linarith only [h,hζ96]
  have hHistory (j : ℕ) (hj : j < 2) (k : Fin (j+1)) : ‖((u j).1 k).2‖ ≤ η₁ := by
    interval_cases j
    · change ‖(0 : ℂ)‖ ≤ η₁
      simpa using hη₁.le
    · fin_cases k
      · change ‖(0 : ℂ)‖ ≤ η₁
        simpa using hη₁.le
      · exact hz.trans ((hX _ rfl).trans (min_le_left _ _))
  have hBounds (j : ℕ) (hj : j < 2) := hShell i.val (P.fast i) rfl (P.support_eq i).le
    ((hCap.trans (min_le_left _ _)).trans (min_le_right _ _)) y O (P.chart i y)
      j (u j).1 (hHistory j hj)
  have hShellFirst : SourceRGShellBounds Dₙ 0 θ Ci Cg (PhysicalT2BulkHistory.shells A V 0) := by
    obtain ⟨⟨hSupp,⟨Gc⟩⟩,hSmooth⟩ := (hBounds 0 (by decide)).1
    exact ⟨⟨hSupp,⟨Gc.shrinkSpatialExponent (hκ.le.trans hκθ) (hθ.trans (min_le_right _ _))⟩⟩,hSmooth⟩
  have hFirstCap : (Ci/Cg)*(Eo*x) ≤ 1 := by
    -- The corrected norm costs at most the finite UV factor Eo.
    have hEmax : Eo ≤ 40 := by
      have hself : jetKernelOneStepSelfConstant ≤ 125 := by
        unfold jetKernelOneStepSelfConstant
        exact ciSup_le jetKernelOneStep_self_sequence_bound
      have hSQ := pow_le_pow_left₀ (show 0 ≤ Real.sqrt Cg₀ / ρ by positivity) hGramOut 2
      unfold Eo
      calc
        _ ≤ 6+4*125*(1/100:ℝ)^2 := by gcongr
        _ ≤ 40 := by norm_num
    have hh := mul_le_mul_of_nonneg_right hEmax hx.le
    have he := mul_le_mul_of_nonneg_left hh (div_nonneg hCi.le hCg.le)
    linarith only [he,hxSmall]
  have hReserve (v : ℂ) (hv : ‖v-1‖ ≤ 1/96) :
      (2*‖v‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt Cg/ρ) ≤ 1 := by
    linarith only [hGram,jetSharp_normalization_reserve v hv]
  have hSecondNorm := hSecond A V (Eo*x) (by positivity) hUnit hShellFirst
    (by simpa using hReserve 1 (by simp)) (hReserve ζ hζ96) hζ96 (hζ' ▸ hz) hFirstCap hVθ
  let E : SourceWord → Raw := fun e => match e with
    | [] => V₀.value
    | f::fs => firstStepOrderedSourceEndpoint w O.shell.p (f,fs)
  let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let B₀ := vacuumPlanarCorrectedCoefficientEnvelope gc E
  have hInvX : s.val ≤ ((4*ρ)⁻¹)^2 := (hCap.trans (min_le_right _ _)).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hSpatial : κ*Real.sqrt (infraredScale O.shell 0) ≤ a.val := by
    rw [hSo]
    have hh := mul_le_mul_of_nonneg_right (hκθ.trans (hθ.trans (min_le_left _ _)))
      (Real.sqrt_nonneg s.val)
    linarith only [hh,ha,mul_nonneg hκOut.le (Real.sqrt_nonneg s.val)]
  have hDegree : 2*ρ*Real.sqrt (infraredScale O.shell 0)/min 1 c.val < 1 := by
    rw [hSo,min_eq_left hc₁]
    have h := Real.sqrt_le_sqrt hInvX
    rw [Real.sqrt_sq (by positivity)] at h
    have ht : Real.sqrt s.val ≤ 1/(4*ρ) := by
      rw [one_div]
      exact h
    have hh := (le_div_iff₀ (by positivity : 0 < 4*ρ)).mp ht
    rw [div_one]
    linarith only [hh]
  let Gout := Go.shrinkSpatialExponent hκ.le (hκθ.trans (hθ.trans (min_le_left _ _)))
  have hVouter := (V₀.normAt_le_of_spatialWeight_le Gout.scale_pos.le
    (hκθ.trans (hθ.trans (min_le_left _ _)))).trans hV₀
  have hwT := physicalT2_packetMarked_translate Q P i y sites
  obtain ⟨hSector,hOrd,hTrans⟩ := emittedNative_correctedSectorBudgets_of_outerCaps
    O V₀ w hwT a c σ hσ Bm hBm hwσ hρ hx Gout
      (physicalT2_pointwise_shrink gc (hκθ.trans (hθ.trans (min_le_left _ _))) hpo)
      hSpatial (hSo.symm ▸ hs₁) hVouter hUnary hBranch hDegree hx₀
  have hPt := emittedSection_correctedInput_limit_of_outerCaps O V₀ w hwT a c σ hσ Bm hBm
    hwσ hρ Gout (physicalT2_pointwise_shrink gc (hκθ.trans (hθ.trans (min_le_left _ _))) hpo)
    hSpatial (hSo.symm ▸ hs₁) (hVouter.trans_lt ENNReal.ofReal_lt_top) hUnary hBranch hDegree
    (by
      have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hVouter).trans_eq
        (ENNReal.toReal_ofReal hx.le)
      exact (mul_le_mul_of_nonneg_left hh (div_nonneg hCi₀.le hCg₀.le)).trans hx₀)
    E (fun _ _ _ _ => le_rfl)
  have hU₀ : U 0 = physicalNativeUVBulkSource O E := physicalT2_firstInput_eq_correctedSource
    Q P i y sites a c hw
  have hDom (w n a x) : ‖U 0 w n a x‖ ≤ ‖B₀ w n a x‖ := by
    rw [hU₀]
    exact le_of_tendsto (hPt w n a x).2.norm (Eventually.of_forall (hPt w n a x).1)
  have hCov : PhysicalT2SourceCovariant C.p (U 0) := by
    intro t e
    rw [hU₀]
    exact physicalNativeUVBulkSource_translate_of_markedNorm Q (P.K i) P.packingSize
      (P.packing i) sites y O V₀ a c σ hσ (hwσ.trans_lt hBm) e t
  let G (j : ℕ) (hj : j < 2) := Classical.choice (hBounds j hj).1.1.2
  let MR (j : ℕ) (hj : j < 2) := SourceMergerRowBounds.ofRescaled
    ((G j hj).shrinkSpatialExponent hκ.le (hκθ.trans (hθ.trans (min_le_right _ _))))
    (physicalT2_pointwise_shrink (C.pair (u j).1)
      (hκθ.trans (hθ.trans (min_le_right _ _))) (hBounds j hj).2)
  have hsEq : sn = infraredScale O.shell 0/2 := by
    simp only [sn,C,A,infraredScale,pow_zero,div_one]
    rfl
  have hMarked' {m : ℕ} (typ : Fin m → Fin 3) :
      Summable (correctionSectorRow B₀ typ κ ρ sn) := by rw [hsEq]; exact hSector typ
  have hOrd' : (∑' z, correctionSectorRow B₀ (fun i : Fin 0 => i.elim0) κ ρ sn z) < 40*x := by
    rw [hsEq]
    exact hOrd.trans_lt (by linarith only [hx])
  have hMass := physicalT2_twoShellSourceMass_of_shellBudgets A V R B₀ hκ.le hρ hCi.le hCg
    hCi.le hCg (hGram.trans (by norm_num)) hGram₈ hxSmall hxSmall₁ hTrans
    (MR 0 (by decide)) (MR 1 (by decide))
    (fun K hK => (show infraredScale Dₙ.shell 1 = sn/2 from infraredScale_succ _ 0) ▸
      hF54 κ hκ ((min_le_left _ _).trans (min_le_left _ _)) Dₙ C.loc K hK)
    hDen hCov hDom hMarked' hOrd'
    ⟨CMass*(Eo*x),hX₁,by positivity,(physicalT2_normAt_degree_mono _ κ (by positivity) (by linarith only [hρ])
      (div_pos C.shell.dStar.property (by positivity))).trans hSecondNorm⟩
  refine ⟨hz.trans ((hX _ rfl).trans ((min_le_right _ _).trans (hη96.trans (by norm_num)))),?_⟩
  intro j hj Γ k e
  exact hMass j hj Γ e

end TiltedIsing.Impl.RG.Packet3
