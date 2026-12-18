-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePureTrackQuartic
public import TiltedIsing.Impl.Reference.PlaneCanonicalGuardedBounds
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import Mathlib.Tactic

/-! # The canonical quartic on a guarded selected C.3 prefix -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed plane contact of the pure reference track gives the
unrescaled canonical quartic on the selected chart. The shell controls
and canonical activity ceiling are chosen before the chart. -/
theorem selectedPositionPlanePureTrack_quartic_eq_prescribed_of_prefixGuards
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S ε : ℝ, 0 < S ∧ 0 < ε ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (J : ℕ),
          let D := packet7C3SelectedChart P i
          let z := nativeStepRatio D g
          let q (k : ℕ) := packet7C3ComplexQuartic D k g
          let base := nativePositionOrdinaryTrackSeedLabels
          let labels (j : ℕ) := (nativePositionTrackLabels base j).2
          let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
          let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
          ∀ {κ A : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < A →
          a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
          (∀ j ≤ J, ‖q j‖ ≤ ε) → (∀ j ≤ J+1, ‖z j‖ ≤ 1/201) →
          (∀ j ≤ J,
            let E := nativeJetPlaneFamilyMass ((labels j).degree 0) κ A (R j) (R j)
              ((labels j).directions 0) (U j 0)
            E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
          ∀ j ≤ J, ((packet7C3Parameters D).sqrtDisc : ℂ)^2 *
            nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
              nativePositionTrimGeometryP (nativeDivisor D g j) 1 (U j) 0
              (.inr nativePositionLocalQuarticColors) =
            criticalComplexPrescribedQuartic D
              (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => q k.val))
              (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => z k.val)) j := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨κK, ρK, ε, hκK, hρK, hε, hRes, hCan⟩ :=
    nativeOrdinaryHistory_canonicalBounds_of_prefixGuards C.κ_pos C.c₁_pos C.cΓ_pos
  refine ⟨S, ε, hS, hε, ?_⟩
  intro W b s P hs
  obtain ⟨θ, Γ, κ₀, a, hθ, hΓ, hκ₀, ha, hQuartic⟩ :=
    selectedPositionPlanePureTrack_quartic_eq_prescribed_of_prefixActivity P
  refine ⟨θ, Γ, κ₀, a, hθ, hΓ, hκ₀, ha, ?_⟩
  intro i g w J D z q base labels U R κ A hκ hκcap hA hΓA hA4 hΓ4 hq hz hActivity
  have hz' k (hk : k ≤ J+1) : ‖z k‖ ≤ 1/96 := (hz k hk).trans (by norm_num)
  have hCanon j (hj : j ≤ J) :=
    hCan D g j (fun k hk => hq k (hk.trans hj))
      (fun k hk => hz' k (hk.trans (Nat.succ_le_succ hj)))
      (fun k hk => (hShell W s b P hs i.1 i.2).2 z k
        (hz' k ((hk.trans hj).trans (Nat.le_succ J))))
  have hOut j (hj : j ≤ J) : nativeDivisor D g (j+1) ≠ 0 ∧
      ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2 := by
    have h := hz (j+1) (Nat.succ_le_succ hj)
    refine ⟨ne_zero_of_norm_sub_one_lt_one ?_,
      (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) h).trans (by norm_num)⟩
    rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
    exact h.trans_lt (by norm_num)
  exact hQuartic i g w J hκ hκcap hA hΓA hA4 hΓ4 hκK hρK hRes
    (fun j hj => (hz j (hj.trans (Nat.le_succ J))).trans (by norm_num)) hOut hActivity
    (fun j hj => (hCanon j hj).1)
    (fun j hj => ⟨(hCanon j hj).2.1, (hCanon j hj).2.2.1, (hCanon j hj).2.2.2.1⟩)
    (fun j hj => (hCanon j hj).2.2.2.2)

end TiltedIsing.Impl.Reference.Packet7R1
