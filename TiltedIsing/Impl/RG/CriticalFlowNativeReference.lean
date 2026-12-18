-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReference
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Admissible reference ratios on the physical native chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- The physical native reference admits the ratios of every real trial with
small weighted quartic increments. Constants precede the packet member
and the depth. The trial uses the quartic reconstructed from its free
increment coordinate (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem criticalReference_admissible_on_packetOneMember
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b)
          (t ε : ℝ) (x : SourceCriticalCoordinates),
          0 < ε → ε ≤ r →
          let M := |t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖
          M ≤ ε →
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          let H := sourceCriticalHistoryOfCoordinates t x
          let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
          let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
          (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * M ^ 2 ∧
            ‖z k‖ < ε ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
          (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * M ^ 2 := by
  obtain ⟨I, Amax, S, _, _, _, _, hI, hAmax, hS, _, _, _, _, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let Index := {u : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    u.2.1.source.chart = kasteleynFamilyChart u.1 ∧
    firstStepFamilyMovingSupportConstant u.2.1.source ≤ support ∧
    u.2.1.s₀.val ≤ S ∧ S2PhysicalChart u.2.1 u.2.2.1 u.2.2.2}
  let D (a : Index) := physicalNativeShellChart (movingNativeChart a.val.2.2.2)
  have hchart (a : Index) :=
    hcharts a.val.1 a.val.2.1 a.property.1 a.property.2.1
      a.property.2.2.1 a.val.2.2.1 a.val.2.2.2 a.property.2.2.2
  have hscale (a : Index) : (D a).shell.dStar.val ≤ S := by
    change a.val.2.2.2.shell.dStar.val / 2 ≤ S
    rw [a.property.2.2.2.1]
    linarith [a.property.2.2.1, a.val.2.1.s₀.property]
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      Amax I S hAmax hI hS (fun a => (hchart a).2.1) (fun a => (hchart a).1) hscale
  have hden (a : Index) : I⁻¹ ≤ ‖linearDispersion (D a).shell 0 (jetMomentumBasis 0)‖ := by
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q, jetMomentumBasis, Prod.norm_def]
    have h := (D a).A.symm.toContinuousLinearMap.le_opNorm ((D a).A q)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, hq] at h
    have hL : ‖(D a).A q‖ ≤ ‖linearDispersion (D a).shell 0 q‖ := by
      rw [adaptedLinearDispersion_norm]
      exact momentumProductNorm_le _
    have hprod := h.trans (mul_le_mul (hchart a).1 hL (norm_nonneg _) hI.le)
    exact (inv_le_iff_one_le_mul₀ hI).mpr (by simpa only [q, mul_comm I] using hprod)
  obtain ⟨r, C, hr, hC, hAdmit⟩ :=
    criticalReference_admissible_of_shellBounds D hκ hc₁ hcΓ (inv_pos.mpr hI) hden hShell
  refine ⟨S, r, C, hS, hr, hC, ?_⟩
  intro W s b P hs i y t ε x hε hεr M hM
  let a : Index := ⟨⟨i.val, P.fast i, y, P.O i y⟩, rfl,
    (P.support_eq i).le, hs, P.chart i y⟩
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hM₀ : 0 ≤ M := add_nonneg (abs_nonneg t) (mul_nonneg hDecay (norm_nonneg _))
  exact hAdmit a (sourceCriticalHistoryOfCoordinates t x).lambda ε M hε hεr hM₀ hM
    (criticalHistoryQuartic_abs_le t x.2.2)

end TiltedIsing.Impl.RG.Packet3
