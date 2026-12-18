-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReferenceScalarShift
import all TiltedIsing.Impl.Reference.ReferenceScalarShift
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius

/-! # Exact one-shell alignment at prescribed quartics and ratios -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Inserting an empty top shell gives the same pure scalar after a
one-shell shift. Both histories are supplied, with the first incoming
ratio duplicated so that the first common shell uses the original ratio. -/
theorem selectedPrescribedScalar_shift (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (q z : ℕ → ℂ) (j : ℕ),
          (∀ k ≤ j, ‖q k‖ ≤ r) → (∀ k ≤ j, ‖z k‖ ≤ 1/96) →
          let D := packet7C3SelectedChart P i
          criticalComplexPrescribedScalar D
            (fun k => if k = 0 then 0 else q (k-1)) (fun k => z (k-1)) (j+1) =
            criticalComplexPrescribedScalar D q z j := by
  obtain ⟨S, _, C, hS, _, _, hMember⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨r, hr, hScaling⟩ :=
    physicalPacketFour_referenceUnrescaled_dyadic_of_shellBounds C.κ_pos C.c₁_pos C.cΓ_pos
  refine ⟨S, r, hS, hr, ?_⟩
  intro W s b P hcap i q z j hq hz D
  let p (k : ℕ) := if k = 0 then 0 else q (k-1)
  let v (k : ℕ) := z (k-1)
  obtain ⟨_, hShell⟩ := hMember W s b P hcap i.1 i.2
  have hRestart := physicalPacketFour_referenceUnrescaled_restart D p v (by simp [p]) j
  have hqShift : (fun k => p (k+1)) = q := by
    funext k
    simp [p]
  have hzShift : (fun k => v (k+1)) = z := by
    funext k
    simp [v]
  rw [hqShift, hzShift] at hRestart
  have hScale := (hScaling D q z j r hr.le le_rfl hq hz
    (fun k hk => referenceScalar_halfCutoff_shellBounds D z k (hShell (fun _ => z k) (k+1) (hz k hk)))
    (fun k hk => hShell z k (hz k hk))).localReadout
  change criticalComplexPrescribedScalar D p v (j+1) = criticalComplexPrescribedScalar D q z j
  simp only [criticalComplexPrescribedScalar, sourceRGAction_localPart_mk]
  have hRead := (congrArg
    (criticalComplexCanonicalUnrescaled (criticalHalfCutoff D) (criticalComplexPureHistory q)
      (JetKernel.zero (criticalHalfCutoff D).shell.p) z true j).localReadout
    (criticalHalfCutoff_scale D (j+1)).symm).trans hScale
  rw [hRestart]
  exact congrArg (fun a : JetLocalCoefficients => a.slope 0 0 /
    linearDispersion D.shell 0 (jetMomentumBasis 0)) hRead

end TiltedIsing.Impl.Reference
