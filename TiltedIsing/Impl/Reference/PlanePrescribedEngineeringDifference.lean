-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import Mathlib.Tactic

/-! # Engineering control of a changed ratio at a retained subset -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Changing the row covariance at fixed field factors retains the usual
engineering powers and pays the ratio difference once. -/
theorem selectedPositionPlaneRetainedSubset_engineeringDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a : ℝ), 0 ≤ a →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let ν z := K.coefficient (nativePositionShellGeometryPAtRatio D j z)
            root dirs keepSource U inputScale orderFactor
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂(ν z - ν z').variation) ≤
          (∏ k, Win k) * (‖factor‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r))) *
          ENNReal.ofReal ((5*r+8) * ‖z-z'‖) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlaneRetainedSubset_weightedDifference_of_inputMass P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  refine ⟨16*B, Γ, κ₀, by positivity, le_max_left _ _, hκ₀, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource U inputScale orderFactor
    a ha Win hWin factor ν
  have hMass := hBound i g j z z' hg hz hz' κ hκ hcap K root dirs hDirs hSlots keepSource U
    inputScale orderFactor hWin
  by_cases hq : r ≤ K.pairs
  · have hR : 0 < R := by dsimp [R]; positivity
    have hG : 0 ≤ G := by dsimp [G]; positivity
    let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞)
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    let F := (a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))
    let C := (B/R)^r * (G*R)^(K.pairs-r) * (2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)
    let E := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
    let M := a^K.degree * (16*B)^r * Γ^(K.pairs-r)
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hF : 0 ≤ F := by dsimp only [F]; positivity
    have hCost : F * C ≤ E * M := by
      refine (K.planeCost_le dirs hDirs hq a B G R ha hB.le hG hR).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        hE
      exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    let S := ENNReal.ofReal ((5*r+8) * ‖z-z'‖)
    change (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(ν z - ν z').variation) ≤
      (∏ k, Win k) * (Tree * (‖factor‖ₑ * (S * ENNReal.ofReal C))) at hMass
    calc
      _ ≤ ENNReal.ofReal F * ((∏ k, Win k) * (Tree * (‖factor‖ₑ * (S * ENNReal.ofReal C)))) :=
        mul_le_mul' le_rfl hMass
      _ = ((∏ k, Win k) * (‖factor‖ₑ * Tree * ENNReal.ofReal (F*C))) * S := by
        rw [ENNReal.ofReal_mul (q := C) hF]
        ac_rfl
      _ ≤ ((∏ k, Win k) * (‖factor‖ₑ * Tree * ENNReal.ofReal (E*M))) * S :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hCost))) le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_mul (q := M) hE]
        change _ = ((∏ k, Win k) * (‖factor‖ₑ * ENNReal.ofReal E) * (Tree * ENNReal.ofReal M)) * S
        ac_rfl
  · have hZero (a : ℂ) : ν a = 0 := K.coefficient_eq_zero_of_pairs_lt (Nat.lt_of_not_ge hq) _ _ _ _ _ _ _
    rw [hZero z, hZero z', sub_zero, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
    exact zero_le

end TiltedIsing.Impl.Reference.Packet7R1
