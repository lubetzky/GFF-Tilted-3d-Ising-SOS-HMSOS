-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3CurvatureShells
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferencePaired
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledEstimates
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledUniformReference
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FlatDerivatives
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Real reference variation on the full-scale C3 chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- The full reference multiplier budgets on the full-scale C3 chart.
In addition to the paired reference action's tree control, these supply its
momentum support and smoothness. -/
theorem physicalPacketFive_c3ReferenceShellBounds_before_member (support : ℝ) (hsupport : 0 < support) :
    ∃ (S m : ℝ) (C : JetFlowConstants), 0 < S ∧ 0 < m ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : C3FirstStepMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := P.O i y
          m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
          ∀ (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
            SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D z true j) := by
  obtain ⟨I,M,S,_,_,_,_,hI,hM,hS,_,_,_,_,hCharts⟩ :=
    movingC3Correction_physicalJets_of_supportBound support hsupport
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart.D = kasteleynBareDispersion x.1 ∧
    x.2.1.source.chart.chi = unitProfile ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ support ∧ x.2.1.s₀.val ≤ S ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let D (x : X) := x.val.2.2.2
  have hChart (x : X) := hCharts x.val.1 x.val.2.1 x.property.1 x.property.2.1
    x.property.2.2.1 x.property.2.2.2.1 x.val.2.2.1 x.val.2.2.2 x.property.2.2.2.2
  have hScale (x : X) : (D x).shell.dStar.val ≤ S := by
    rw [show (D x).shell.dStar = x.val.2.1.s₀ from (x.property.2.2.2.2).1]
    exact x.property.2.2.2.1
  have hProfile (x : X) : (D x).shell.chi = unitProfile :=
    (funext (x.property.2.2.2.2).2.2.2.2.2).trans x.property.2.1
  obtain ⟨κ,c₁,cΓ,hκ,hc₁,hcΓ,hShell⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey hProfile
      M I S hM hI hS (fun x => (hChart x).2.1) (fun x => (hChart x).1) hScale
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κ₀,hκ₀,hChoose⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C,hCκ,hC₁,hCΓ,hC⟩ :=
    hChoose ⟨min κ₀ κ,lt_min hκ₀ hκ⟩ (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  have hSin (x : X) (z : ℕ → ℂ) (J : ℕ) (hz : ‖z J‖ ≤ 1/96) :
      SourceRGShellBounds (D x) J C.κ C.c₁ C.cΓ (criticalComplexShells (D x) z true J) := by
    obtain ⟨⟨hSupport, ⟨T⟩⟩, hSmooth⟩ := hShell x z J hz
    rw [hC₁,hCΓ]
    exact ⟨⟨hSupport, coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le
      (hCκ.trans_le (min_le_right _ _))⟩, hSmooth⟩
  have hLinear (x : X) : I⁻¹ ≤ ‖linearDispersion (D x).shell 0 (jetMomentumBasis 0)‖ := by
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q,jetMomentumBasis,Prod.norm_def]
    have h := (D x).A.symm.toContinuousLinearMap.le_opNorm ((D x).A q)
    change ‖(D x).A.symm ((D x).A q)‖ ≤ ‖(D x).A.symm.toContinuousLinearMap‖ * ‖(D x).A q‖ at h
    rw [(D x).A.symm_apply_apply,hq] at h
    rw [adaptedLinearDispersion_norm,← one_div,div_le_iff₀ hI,mul_comm _ I]
    exact h.trans (mul_le_mul (hChart x).1 (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  have hm : 0 < I⁻¹ := inv_pos.mpr hI
  refine ⟨S, I⁻¹, C, hS, hm, hC, ?_⟩
  intro W s b P hcap i y
  have hBare : (P.source i).chart.D = kasteleynBareDispersion i.val := by
    change (P.source i).toDressedDispersionSourceData.chart.D = _
    rw [P.source_eq]
    rfl
  have hProfile : (P.source i).chart.chi = unitProfile := by
    change (P.source i).toDressedDispersionSourceData.chart.chi = _
    rw [P.source_eq]
    rfl
  let x : X := ⟨⟨i.val, P.fast i, y, P.O i y⟩, hBare, hProfile,
    (P.support_eq i).le, hcap, P.chart i y⟩
  exact ⟨hLinear x, hSin x⟩

/-- The full-scale normalized reference beta varies along histories with
terminal flattening, and the flat part has a uniformly bounded second
derivative. A flat value estimate is used separately when estimating the
real flat difference (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFive_c3ReferenceTerminalEstimates
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r B M : ℝ, 0 < S ∧ 0 < r ∧ 0 < B ∧ 0 ≤ M ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : C3FirstStepMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := P.O i y
          (∀ e ρ : ℝ, 0 < e → e ≤ r → 0 ≤ ρ →
            let R (H : SourceCriticalHistory) j :=
              normalizedPureReferenceBeta D H.lambda j -
                normalizedPureReferenceBeta D (fun _ => H.lambda j) j
            (∀ H, SourceCriticalHistorySmall H e ρ → ∀ j,
              criticalFlowHistoryWeight j * |R H j| ≤ B * e * ρ) ∧
            ∀ H H', SourceCriticalHistorySmall H e ρ → SourceCriticalHistorySmall H' e ρ →
              H.lambda 0 = H'.lambda 0 → ∀ j,
              criticalFlowHistoryWeight j * |R H' j - R H j| ≤
                B * e * (sourceCriticalHistoryDistance H H').toReal) ∧
          ∀ (j : ℕ) (t : ℝ), |t| ≤ 2 * r →
            let f := fun u => normalizedPureReferenceBeta D (fun _ => u) j
            DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧ |deriv (deriv f) t| ≤ M := by
  obtain ⟨S,m,K,hS,hm,hK,hMember⟩ := physicalPacketFive_c3ReferenceShellBounds_before_member support hsupport
  obtain ⟨rβ,B,hrβ,hB,hVariation⟩ := normalizedPureReferenceBeta_terminalVariation_of_shellBounds K hK hm
  obtain ⟨r₀,M,hr₀,hM,hFlat⟩ := normalizedPureReferenceBeta_flat_secondDerivative_of_shellBounds K hK hm
  refine ⟨S,min rβ r₀,B,M,hS,lt_min hrβ hr₀,hB,hM,?_⟩
  intro W s b P hs i y D
  obtain ⟨hLinear,hShell⟩ := hMember W s b P hs i y
  exact ⟨fun e ρ he her hρ => hVariation D hLinear hShell e ρ he (her.trans (min_le_left _ _)) hρ,
    fun j t ht => hFlat D hLinear hShell j t
      (ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))⟩

end TiltedIsing.Impl.RG.Packet3
