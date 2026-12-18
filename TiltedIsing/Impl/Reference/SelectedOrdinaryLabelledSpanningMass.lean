-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistoryMass
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import Mathlib.Tactic

/-! # Weighted spanning line of the actual labelled Wick placement -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

/-- Each coordinate of the actual labelled placement covariance is
continuous in the two endpoint positions. -/
theorem continuous_nativeOrdinaryLabelledPlacementCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L) {q : ℕ}
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (h k : Fin q) :
    Continuous (fun p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ p.1 p.2 d e h k) := by
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let a := (-(Q.sqrtDisc : ℂ)/(s : ℂ)) *
    (((s : ℂ)⁻¹)^((d h).length+(e k).length) * (-1 : ℂ)^(d h).length)
  let diff (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := s⁻¹ • (p.2 k - p.1 h)
  let K := absorbedTorusShellCoordinate Q c L j (nativeStepRatio D g j)
    (if χ h then 1 else -1) ((d h).count 0+(e k).count 0) ((d h).count 1+(e k).count 1)
  have hEq (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :
      nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ p.1 p.2 d e h k =
        if χ h = ψ k then a * K (diff p) else 0 :=
    nativeOrdinaryOccurrenceJet_contract_units D g hL j (χ h) (ψ k) (p.1 h) (p.2 k) (d h) (e k)
  by_cases hh : χ h = ψ k
  · simp_rw [hEq, if_pos hh]
    have hK : Continuous K := by
      unfold K absorbedTorusShellCoordinate
      exact continuous_torusProbeKernel c L (fun p =>
        infraredMomentumPower ((d h).count 0+(e k).count 0) ((d h).count 1+(e k).count 1) p *
          Q.shellMultiplier c j (nativeStepRatio D g j) (if χ h then 1 else -1) p)
    have hdiff : Continuous diff := by unfold diff; fun_prop
    exact continuous_const.mul (hK.comp hdiff)
  · simp_rw [hEq, if_neg hh]
    exact continuous_const

/-- In the central displacement coordinate (white position minus black
position), the selected entry pays the two endpoint derivative lengths
and the incoming spatial weight. -/
theorem selectedOrdinaryLabelledPlacement_centralMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L →
        ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ → ∀ {q : ℕ}
        (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
        (h k : Fin q) (hd : (d h).length + (e k).length ≤ 4)
        (u v : (ℝ × ℝ) → Fin q → ℝ × ℝ)
        (hx : ∀ x, v x k - u x h = x),
          (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) ((c/2)*L/2),
            ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
            ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e h k‖ₑ) ≤
              ENNReal.ofReal (B * r^((d h).length + (e k).length) / r) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedOrdinaryLabelledLine_centralMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D c r hz L hL κ hκ hκ₀' q χ ψ d e h k hd u v hx
  let Q := packet7C3Parameters D
  let s := c/2
  let A := (d h).count 0 + (e k).count 0
  let B' := (d h).count 1 + (e k).count 1
  have hOrder : A + B' = (d h).length + (e k).length := by
    dsimp [A,B']
    have hd' := count_coordinates (d h)
    have he' := count_coordinates (e k)
    omega
  by_cases hχ : χ h = ψ k
  · have hEq (x : ℝ × ℝ) :
        ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e h k‖ₑ =
          ‖(-(Q.sqrtDisc : ℂ)/(s : ℂ)) * ((s : ℂ)⁻¹)^(A+B') *
            absorbedTorusShellCoordinate Q c L j (nativeStepRatio D g j)
              (if χ h then 1 else -1) A B' (s⁻¹ • x)‖ₑ := by
      have he := nativeOrdinaryOccurrenceJet_contract_units D g hL j
        (χ h) (ψ k) (u x h) (v x k) (d h) (e k)
      change nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e h k = _ at he
      rw [he]
      change ‖(if χ h = ψ k then
        (-(Q.sqrtDisc : ℂ)/(s : ℂ)) * (((s : ℂ)⁻¹)^((d h).length+(e k).length) *
          (-1 : ℂ)^(d h).length) * absorbedTorusShellCoordinate Q c L j
            (nativeStepRatio D g j) (if χ h then 1 else -1) A B' (s⁻¹ • (v x k-u x h))
        else 0)‖ₑ = _
      simp only [hχ, ite_true, hx, hOrder]
      simp only [enorm_mul, enorm_pow, enorm_neg, enorm_one, one_pow, one_mul, mul_assoc]
    simp_rw [hEq, ← hOrder]
    exact H i g j hz hL (if χ h then 1 else -1) κ hκ hκ₀' A B' (hOrder.trans_le hd)
  · have hzero (x : ℝ × ℝ) :
        nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e h k = 0 := by
      have he := nativeOrdinaryOccurrenceJet_contract_units D g hL j
        (χ h) (ψ k) (u x h) (v x k) (d h) (e k)
      change nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u x) (v x) d e h k = _ at he
      rw [he]
      exact ite_eq_right hχ
    simp [hzero]

end TiltedIsing.Impl.Reference.Packet7R1
