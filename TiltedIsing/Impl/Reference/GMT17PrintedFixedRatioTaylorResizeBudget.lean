-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReference
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Uniform Taylor matching and shell budgets under physical resizes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51
open GMT17NativeShell (unitProfile)

/-- The common shell and kinetic budgets used by the fixed-ratio
comparison cover every positive resize of an eligible native chart.
The adaptation and profile retain the original bounds, and the
resized scale has the same upper bound as the base scale. -/
theorem printedFixedRatioTaylorShellBudget_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ (S m : ℝ) (C : JetFlowConstants), 0 < S ∧ 0 < m ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (t : {x : ℝ // 0 < x}) (ht : t.val ≤ A.shell.dStar.val),
            let D := criticalResizeCutoff A t ht
            m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
            ∀ (z : ℂ), ‖z‖ ≤ 1 / 96 → ∀ j,
              Nonempty (JetKernelTreeShellControl
                (sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true j))
                C.κ (infraredScale D.shell j) C.c₁ C.cΓ) := by
  obtain ⟨I, M, S, _, _, _, _, hI, hM, hS, _, _, _, _, hCharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let B (O : AdaptedInfraredCutoffData) := physicalNativeShellChart (movingNativeChart O)
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) × DressedSourceParameter F.s₀.val F.bStar ×
        (O : AdaptedInfraredCutoffData) × {t : {v : ℝ // 0 < v} // t.val ≤ (B O).shell.dStar.val} //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ support ∧ x.2.1.s₀.val ≤ S ∧
      S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2.1}
  let D (x : X) := criticalResizeCutoff (B x.val.2.2.2.1)
    x.val.2.2.2.2.val x.val.2.2.2.2.property
  have hChart (x : X) := hCharts x.val.1 x.val.2.1 x.property.1 x.property.2.1
    x.property.2.2.1 x.val.2.2.1 x.val.2.2.2.1 x.property.2.2.2
  have hScale (x : X) : (D x).shell.dStar.val ≤ S := by
    change x.val.2.2.2.2.val.val ≤ S
    refine x.val.2.2.2.2.property.trans ?_
    change x.val.2.2.2.1.shell.dStar.val / 2 ≤ S
    rw [x.property.2.2.2.1]
    linarith only [x.property.2.2.1, x.val.2.1.s₀.property]
  obtain ⟨κ, c₁, cΓ, hκ, h₁, hΓ, hShell⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart D unitProfile
      GMT17Native.unitProfile_gevrey (fun _ => rfl)
      M I S hM hI hS (fun x => (hChart x).2.1) (fun x => (hChart x).1) hScale
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κ₀, hκ₀, hChoose⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, hC⟩ :=
    hChoose ⟨min κ₀ κ, lt_min hκ₀ hκ⟩ (min_le_left _ _) c₁ cΓ h₁ hΓ
  refine ⟨S, I⁻¹, C, hS, inv_pos.mpr hI, hC, ?_⟩
  intro W s b P hs i y A t ht E
  let x : X := ⟨⟨i.val, P.fast i, y, P.O i y, ⟨t, ht⟩⟩, rfl, (P.support_eq i).le, hs, P.chart i y⟩
  change I⁻¹ ≤ ‖linearDispersion (D x).shell 0 (jetMomentumBasis 0)‖ ∧ _
  constructor
  · let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q, jetMomentumBasis, Prod.norm_def]
    have h := (D x).A.symm.toContinuousLinearMap.le_opNorm ((D x).A q)
    change ‖(D x).A.symm ((D x).A q)‖ ≤ ‖(D x).A.symm.toContinuousLinearMap‖ * ‖(D x).A q‖ at h
    rw [(D x).A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    exact h.trans (mul_le_mul (hChart x).1 (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  · intro z hz j
    change Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing (D x) (criticalComplexShells (D x) (fun _ => z) true j))
      C.κ (infraredScale (D x).shell j) C.c₁ C.cΓ)
    obtain ⟨T⟩ := hShell x z hz j
    rw [hC₁, hCΓ]
    exact coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le
      (hCκ.trans_le (min_le_right _ _))

end TiltedIsing.Impl.Reference.GMT17Printed
