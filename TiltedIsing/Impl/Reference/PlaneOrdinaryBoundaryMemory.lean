-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrdinarySuffixDecay
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
import Mathlib.Tactic

/-! # Ordinary memory of the aligned boundary -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For the two zero-extended seeds on the same native calendar, the
initial ordinary discrepancy has the seven-eighths memory bound.
The first common step is charged for the unequal relevant rows. -/
theorem selectedPositionPlaneAlignedBoundary_ordinaryDifference_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let cut := nativePositionTrackLabels base 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
        ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let U := nativePositionSumWords seed (0 : NativePositionWords cut.2)
      let V := nativePositionPlaneWords_half common.2
        (nativePositionSumWords (0 : NativePositionWords base.2)
          (nativePositionPlaneTrack base D g 1 0 seed 1))
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g 1 (k+1))
      let X := nativePositionPlanePrescribedTrack common D 0 U entry
      let Y := nativePositionPlanePrescribedTrack common D 0 V entry
      let L := nativePositionTrackLabels common
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let mass (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((L k).2.degree m) κ ρ (R k) (R k) ((L k).2.directions m)
      let E k := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (X k 0 l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (Y k 0 l))
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ k m, mass k m (X k m) < ⊤ ∧ mass k m (Y k m) < ⊤) →
      (∀ k, ENNReal.ofReal θ * E k ≤ 1/2 ∧
        320*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ*E k ≤ 1/100) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ k ≤ 1, let A := (nativePositionTrackLabels base k).2
        nativeJetPlaneFamilyMass (A.degree 0) κ ρ (R k) (R k) (A.directions 0)
          (nativePositionPlaneTrack base D g 1 0 seed k 0) ≤ ENNReal.ofReal (B*‖g‖)) →
      ∀ k, mass k 0 (X k 0 - Y k 0) ≤ ENNReal.ofReal
        ((2*B*(1+((3/5 : ℝ) + 1/100 + 1/100 + 32*nativePositionPlaneTrimConstant κ) /
          decay (7/8)))*‖g‖*decay (7/8)^k) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hSuffix⟩ :=
    selectedPositionPlanePrescribedTrack_ordinaryDifference_le_of_commonSuffix P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hκcap hρ hGram hUnary i g base seed D cut common U V entry X Y L R mass E
    hz hDirs hFin hAct B hB hBase k
  let T := nativePositionPlaneTrimConstant κ
  let F : ℝ := (3/5 : ℝ) + 1/100 + 1/100 + 32*T
  let r := decay (7/8)
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hr : 0 < r := decay_pos _
  have hBoundary :
      mass 0 0 (X 0 0 - Y 0 0) ≤ ENNReal.ofReal (2*B*‖g‖) := by
    have h := nativePositionPlaneOrdinaryShiftBoundaryMass_le base D g seed κ ρ hρ.le _ hBase
    have hV : V = nativePositionSumWords (0 : NativePositionWords base.2)
        (nativePositionPlaneWords_half cut.2 (nativePositionPlaneTrack base D g 1 0 seed 1)) := by
      funext m l
      cases l with
      | inl l =>
        dsimp only [V, common, nativePositionPlaneWords_half, nativePositionSumWords]
        dsimp only [nativePositionSumWordLabels, Sum.elim]
        let Pos := (Fin (base.2.degree m l) ⊕ Fin m.val) → ℝ × ℝ
        change ((Real.sqrt (1/2))^(base.2.degree m l) *
          (1/2 : ℝ)^(ordinaryJetOrder (base.2.directions m l) + m.val) / (1/2 : ℝ)^2) •
            (0 : VectorMeasure Pos ℂ).map (fun x : Pos => (1/2 : ℝ) • x) =
          (0 : VectorMeasure Pos ℂ)
        rw [VectorMeasure.map_zero, smul_zero]
      | inr l => rfl
    have h₀ : mass 0 0 (X 0 0 - Y 0 0) = mass 0 0 (U 0 - V 0) := rfl
    rw [h₀, hV]
    simp only [mass, L, nativePositionTrackLabels, R, pow_zero, inv_one, U, common, cut]
    refine h.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hCommonDirs (m) (l) (p) : (common.2.directions m l p).length ≤ 2 := by
    cases l with
    | inl l => exact hDirs m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs 1 m l p
  cases k with
  | zero =>
    refine hBoundary.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_zero, mul_one]
    have h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hB)
      (div_nonneg hF hr.le)) (norm_nonneg g)
    change 2*B*‖g‖ ≤ 2*B*(1+F/r)*‖g‖
    nlinarith
  | succ n =>
    have h := hSuffix κ ρ hκ hκcap hρ hGram hUnary i g common 0 U V entry entry hz
      (fun k _ => ⟨_, rfl, rfl⟩)
      (nativePositionTrackLabels_directions_length_le_two common hCommonDirs)
      (fun j _ => hFin j) (fun j _ => hAct j) n
    rw [show 0+1+n = n+1 by omega] at h
    have hMass : mass (n+1) 0 (X (n+1) 0 - Y (n+1) 0) ≤
        ENNReal.ofReal r ^ n *
          (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*ENNReal.ofReal T) *
            ENNReal.ofReal (2*B*‖g‖) := by
      exact h.trans (mul_le_mul' le_rfl hBoundary)
    have hFE : (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*ENNReal.ofReal T) = ENNReal.ofReal F := by
      have hNum : ((3/5 : ℝ≥0∞) + 1/100 + 1/100) = ENNReal.ofReal (3/5+1/100+1/100) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num : 0 ≤ (1/100 : ℝ)),
          ENNReal.ofReal_add (by norm_num) (by norm_num : 0 ≤ (1/100 : ℝ))]
        norm_num [ENNReal.ofReal_div_of_pos]
      rw [hNum, ← ENNReal.ofReal_ofNat (n := 32), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    rw [hFE, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (by positivity)] at hMass
    refine hMass.trans (ENNReal.ofReal_le_ofReal ?_)
    change r^n*F*(2*B*‖g‖) ≤ 2*B*(1+F/r)*‖g‖*r^(n+1)
    rw [pow_succ]
    have hTerm : 0 ≤ r := hr.le
    have hEq : (1+F/r)*r = r+F := by field_simp
    calc
      _ ≤ r^n*(r+F)*(2*B*‖g‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr.le _)) (by positivity)
      _ = _ := by rw [← hEq]; ring

end TiltedIsing.Impl.Reference.Packet7R1
