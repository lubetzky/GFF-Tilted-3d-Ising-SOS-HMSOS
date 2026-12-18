-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryDifferenceStep
import TiltedIsing.Impl.Reference.PositionPlaneEndpointCarry
import Mathlib.Tactic

/-! # The first common shell after an ordinary entry changes -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

universe v

/-- The first common shell after a change can receive different relevant
contacts. Pay the weighted Taylor carry for those words in this shell;
the common outgoing contacts then agree on all relevant labels. -/
theorem selectedPositionPlaneOrdinaryShell_differenceMass_le_of_weighted
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let ζ := nativeDivisor D g (j+1)
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} {C : Fin 2 → Type v} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U V : NativePositionWords labels)
        (a : ∀ m, C m → ℂ),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n l).variation) < ⊤) →
      let E := ∑' l, max (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (U 0 l))
        (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (V 0 l))
      let Δ := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) ((U - V) 0)
      ENNReal.ofReal θ * E ≤ 1/2 →
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j
      nativeJetPlaneFamilyMass (new.degree 0) κ ρ (R/2) (R/2) (new.directions 0)
        (rows U a 0 - rows V a 0) ≤
      ((3/5 : ℝ≥0∞) + ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) +
        320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ +
      32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
        nativePositionPlaneRelevantMass labels κ ρ R 0 (U - V) := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := nativePositionShellRowsP_unary_differenceMass_le.{0,v} P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneOrdinaryConnectedSeries_difference_mass_le P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j D R ζ hz hDiv κ hκ hcap ρ hρ hρΓ I C labels contacts U V a
    hDirs hU hV E Δ hE new rows
  let Γ := max Γu Γc
  have hRoot : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3/4)]
    linarith
  have hUnaryReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  have hΓρ : Γ ≤ (ρ/4)^2 := by
    have hS : Real.sqrt Γ ≤ ρ/4 := by
      dsimp only [Γ] at *
      nlinarith [Real.sqrt_nonneg (max Γu Γc)]
    have hS2 := Real.sq_sqrt (show 0 ≤ Γ from zero_le_one.trans (hΓu.trans (le_max_left ..)))
    nlinarith [sq_nonneg (ρ/4 - Real.sqrt Γ),
      mul_nonneg (sub_nonneg.mpr hS) (Real.sqrt_nonneg Γ)]
  have hConnReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γc ≤ ρ := by
    have hc := Real.sqrt_le_sqrt (le_max_right Γu Γc)
    dsimp only [Γ] at *
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  let mass (l : NativePositionShellLabel labels (C := C) 0) :=
    nativePositionPlaneLabelMass κ ρ (R/2) (new.directions 0 l) (rows U a 0 l - rows V a 0 l)
  let wick (r : ℕ) := ∑' p : NativePositionShellTuple I 0 r,
    ∑' l : NativePositionWickBranch labels 0 p, mass (.wick r p l.1.val l.1.property l.2)
  have hSplit :
      (∑' l, mass l) = (∑' l : I 0, ∑' b, mass (.carry l b)) +
        wick 0 + ∑' n, wick (n+1) := by
    rw [nativePositionShellLabel_tsum]
    change (∑' l : I 0, ∑' b, mass (.carry l b)) + ((∑' r, wick r) +
      ∑' c : C 0, mass (.contact c)) = _
    have hContact (c : C 0) : mass (.contact c) = 0 := by
      have hSame : rows U a 0 (.contact c) = rows V a 0 (.contact c) := rfl
      unfold mass
      rw [hSame, sub_self]
      simp [nativePositionPlaneLabelMass]
    simp only [hContact, tsum_zero, add_zero]
    rw [tsum_eq_zero_add' (f := wick) ENNReal.summable, add_assoc]
  have hCarry := nativePositionShellRowsP_ordinaryCarry_difference_le_of_weighted labels contacts D g j
    κ ρ hκ hρ.le U V a (hDiv.trans (by norm_num)) (hU 0) (hV 0)
  have hΔ : nativePositionPlaneIrrelevantMass labels κ ρ R 0 (U - V) ≤ Δ := by
    unfold nativePositionPlaneIrrelevantMass Δ nativeJetPlaneFamilyMass
    apply ENNReal.tsum_le_tsum
    intro l
    split_ifs <;> simp [nativePositionPlaneLabelMass]
  have hu := hUnary i g j hz κ hκ (hcap.trans (min_le_left ..)) labels contacts 0 U V a a
    ρ ρ hρ.le hρ hUnaryReserve ((le_max_left Γu Γc).trans hΓρ) (hDirs 0) (hU 0) (hV 0)
  have hc := hConnected i g j hz κ hκ (hcap.trans (min_le_right ..)) labels U V ρ ρ hρ.le
    hDirs hConnReserve hU hV (by
      simpa only [E, nativePositionPlaneLabelMass, Fin.val_zero, add_zero] using hE)
  have hUnaryFactor : ENNReal.ofReal (512*Γu/ρ^2 * nativePositionPlaneTrimConstant κ) ≤
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [le_max_left Γu Γc]) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ)
  change (∑' l, mass l) ≤ _
  rw [hSplit, add_mul, add_mul]
  let c := 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
    nativePositionPlaneRelevantMass labels κ ρ R 0 (U - V)
  change _ ≤ (3/5 * Δ + ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) * Δ +
    (320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ) + c
  rw [show (3/5 * Δ + ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) * Δ +
      (320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ) + c =
      (3/5 * Δ + c) + ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) * Δ +
        (320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ by ac_rfl]
  refine add_le_add (add_le_add (hCarry.trans (add_le_add (mul_le_mul' le_rfl hΔ) le_rfl)) ?_) ?_
  · have hu' : wick 0 ≤ ENNReal.ofReal (512*Γu/ρ^2 * nativePositionPlaneTrimConstant κ) * Δ := by
      simpa only [wick, mass, rows, new, D, R, Δ, ite_eq_left rfl, ite_true,
        one_pow, one_smul, nativeJetPlaneFamilyMass, Pi.sub_apply] using hu
    exact hu'.trans (mul_le_mul' hUnaryFactor le_rfl)
  · refine (nativePositionShellRowsP_connected_differenceMass_le labels contacts D g j κ ρ
      U V a a).trans ?_
    simpa only [E, Δ, nativePositionPlaneLabelMass, nativeJetPlaneFamilyMass, Fin.val_zero,
      add_zero, Pi.sub_apply] using hc

end TiltedIsing.Impl.Reference.Packet7R1
