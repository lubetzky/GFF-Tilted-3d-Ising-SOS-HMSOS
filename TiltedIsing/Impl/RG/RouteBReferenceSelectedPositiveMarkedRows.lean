-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedDiagonal
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.Reference.W4MarkedAnalyticDataProof
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.W4MarkedWickSmall
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import TiltedIsing.Impl.Reference.W4MarkedLabelSum

/-! # Size and neutrality of the marked root in the selected UV comparison -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Putting both chirality weights and incoming field units into the
marked root preserves its size and flavour support on the selected disc. -/
theorem routeB_selectedUVPositiveMarkedRows_sizeData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
      ∀ (weight : Bool → ℂ),
      let D := packet7C3SelectedChart P i
      let u (χ : Bool) : ℤˣ := if χ then 1 else -1
      let L (χ : Bool) := markedUVPositionLabels D (u χ)
      let I := Bool × MarkedUVPositionIndex 1
      let deg (l : I) := (L l.1).degree 1 l.2
      let col (l : I) := (L l.1).colors 1 l.2
      let dirs (l : I) := (L l.1).directions 1 l.2
      let d := (nativeDivisor D g 0)⁻¹
      let Y (l : I) := (weight l.1 * d^(deg l/2)) • markedUVPositionSeed D g (u l.1) 1 l.2
      let V (l : I) := (Y l).map (fermionRestrict (deg l) 1)
      ‖nativeStepRatio D g 0‖ ≤ 1/201 →
      PlaneLabelSizeData D deg dirs V (2 * infraredScale D.shell 0) ∧
      (∀ l, PlaneFlavourNeutral D (col l) ∨ V l = 0) := by
  obtain ⟨_, η, δ, _, hη, hδ, hSeed⟩ :=
    routeB_selectedNativeMarkedUVSeed_of_properWords P 2 (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro i g hg weight D u L I deg col dirs d Y V hz
  have hd : ‖d‖ ≤ 4 := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz).trans (by norm_num)
  have hd' : 1 * Real.sqrt ‖d‖ ≤ 2 := by
    rw [one_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hd)
  have hScaled (χ : Bool) :
      nativeJetPlaneFamilyMass (fun l : MarkedUVPositionIndex 1 => deg (χ,l)) η 1 1 1
        (fun l => dirs (χ,l)) (fun l => Y (χ,l)) < ⊤ := by
    obtain ⟨_, hm, _⟩ := hSeed i g (mem_ball_zero_iff.mpr hg) (u χ)
    have h := (plane_degreeReserve (L χ) 1 η 2 1 1 zero_le_one d hd'
      (markedUVPositionSeed D g (u χ))).trans_lt hm
    simpa only [Y, smul_smul] using
      markedFamilyMass_smul_lt_top _ η 1 1 1 _ _ (weight χ) h
  have hMass : nativeJetPlaneFamilyMass deg η 1 1 1 dirs Y < ⊤ := by
    rw [nativeJetPlaneFamilyMass, ENNReal.tsum_prod', tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun χ _ => hScaled χ)
  constructor
  · have h := planeLabelSizeData_markedPush D deg dirs Y hη.le zero_lt_one zero_lt_one
      (fun _ _ => Nat.zero_le _) hMass.ne (R := 0) le_rfl (c := 1) le_rfl (by simp) (by simp)
    simpa only [PlaneLabelSizeData, V, dirs, L, List.length_nil, Finset.sum_const_zero, pow_zero] using h
  · intro l
    by_cases h : PlaneFlavourNeutral D (col l)
    · exact Or.inl h
    · obtain ⟨ω, hω⟩ := exists_chirality_ne_zero_of_not_planeFlavourNeutral D (col l) h
      have hU := markedUVPositionSeed_eq_zero_of_chirality D g (u l.1) l.2 ω hω
      exact Or.inr (by simp [V, Y, hU])

end TiltedIsing.Impl.Reference.Packet7R1
