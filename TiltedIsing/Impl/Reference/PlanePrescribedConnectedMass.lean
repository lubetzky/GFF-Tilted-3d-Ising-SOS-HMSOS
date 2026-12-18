-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedRatioOrderBudget
import TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import Mathlib.Tactic

/-! # Uniform connected mass at a prescribed plane ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At any guarded prescribed ratio, a connected tuple has a geometric
bound with the same degree reserve and its prescribed field factors. -/
theorem selectedPositionPlaneConnectedTuple_geometricMassAtRatio_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r → ∀ hm : m ≤ 1,
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
          (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z) nativePositionTrimGeometryP
            root dirs keepSource hm U inputScale orderFactor ζ l.2) ≤
          (448 : ℝ≥0∞) * ENNReal.ofReal
            (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
          ‖orderFactor‖ₑ * ENNReal.ofReal θ ^ r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
              ∂((inputScale k ^ (f k/2)) • U k).variation) := by
  classical
  obtain ⟨θg, Γg, κg, hθg, hΓg, hκg, hGen⟩ :=
    selectedPositionPlaneConnectedTuple_geometricMass_of_inputMass P
  obtain ⟨θd, Γd, κd, hθd, hΓd, hκd, hDiff⟩ :=
    selectedPositionPlaneConnectedTuple_geometricRatioDifference_of_inputMass P
  let θ := 2*max θg θd
  let Γ := max Γg Γd
  have hθ : 0 < θ := mul_pos (by norm_num) (hθg.trans_le (le_max_left ..))
  refine ⟨θ, Γ, min κg κd, hθ, hΓg.trans (le_max_left ..), lt_min hκg hκd, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r m f src β hr hm root dirs hDirs hSlots keepSource U inputScale orderFactor
    ζ ρ A hρ hReserve Win hWin trim
  let row a (l : NativePositionTrimFamilyLabel trim) :=
    l.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j a) nativePositionTrimGeometryP
      root dirs keepSource hm U inputScale orderFactor ζ l.2
  let mass := nativeJetPlaneFamilyMass (m := m) (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
  let C := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let X := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
    R^(ordinaryJetOrder (dirs k)+src k) / R^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂((inputScale k^(f k/2)) • U k).variation
  have hRes (G : ℝ) (hG : G ≤ Γ) :
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4*Real.sqrt G ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 4))).trans hReserve
  let z₀ := nativeStepRatio D g j
  have hG : mass (row z₀) ≤ 32*C*‖orderFactor‖ₑ*ENNReal.ofReal θg^r*X :=
    hGen i g j (hg.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..)) β hr hm root dirs hDirs hSlots
      keepSource U inputScale orderFactor ζ ρ A hρ (hRes Γg (le_max_left ..)) hWin
  have hD : mass (row z-row z₀) ≤
      32*C*‖orderFactor‖ₑ*ENNReal.ofReal θd^r*ENNReal.ofReal ((5*r+8)*‖z-z₀‖)*X :=
    hDiff i g j z z₀ hg hz hg κ hκ (hcap.trans (min_le_right ..)) β hr hm root dirs hDirs hSlots
      keepSource U inputScale orderFactor ζ ρ A hρ (hRes Γd (le_max_right ..)) hWin
  have hPow (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ max θg θd) :
      ENNReal.ofReal x^r ≤ ENNReal.ofReal θ^r :=
    pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hx'.trans (by dsimp [θ]; linarith [hθg, le_max_left θg θd]))) _
  have hPrice : ENNReal.ofReal θd^r * ENNReal.ofReal ((5*r+8)*‖z-z₀‖) ≤
       13 * ENNReal.ofReal θ^r := by
    rw [← ENNReal.ofReal_pow hθd.le, ← ENNReal.ofReal_mul (pow_nonneg hθd.le _),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow hθ.le,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (13 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have hz₀ : ‖z-z₀‖ ≤ 1 := (norm_sub_le _ _).trans (by dsimp [z₀]; linarith)
    have hN : (r : ℝ) ≤ 2^r := by
      exact_mod_cast (Nat.le_succ r).trans (by simpa using Nat.choose_succ_le_two_pow r 1)
    have hOne : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hBase : 2*θd ≤ θ := mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)
    calc
      _ ≤ θd^r * ((13*2^r)*1) := by gcongr <;> linarith
      _ = 13 * (2*θd)^r := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have hSplit : mass (row z) ≤ mass (row z-row z₀) + mass (row z₀) := by
    let O : ∀ l : NativePositionTrimFamilyLabel trim,
        VectorMeasure ((Fin l.1.degree ⊕ Fin m) → ℝ × ℝ) ℂ := 0
    have hTriangle := nativeJetPlaneFamilyMass_sub_le (m := m)
      (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
      κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row z) (row z₀) O
    change mass (row z-O) ≤ mass (row z-row z₀) + mass (row z₀-O) at hTriangle
    rwa [show O = 0 from rfl, sub_zero, sub_zero] at hTriangle
  let B₀ := 32 * C * ‖orderFactor‖ₑ
  let T := ENNReal.ofReal θ^r
  let S := ENNReal.ofReal ((5*r+8)*‖z-z₀‖)
  have hD' : mass (row z-row z₀) ≤ B₀ * (13 * T) * X := by
    change mass (row z-row z₀) ≤ B₀ * (13 * T) * X
    calc
      _ ≤ B₀ * ENNReal.ofReal θd^r * S * X := hD
      _ = B₀ * (ENNReal.ofReal θd^r * S) * X := by rw [mul_assoc B₀]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hPrice) le_rfl
  have hG' : mass (row z₀) ≤ B₀ * T * X :=
    hG.trans (mul_le_mul' (mul_le_mul' le_rfl (hPow θg hθg.le (le_max_left ..))) le_rfl)
  change mass (row z) ≤ (448 : ℝ≥0∞) * C * ‖orderFactor‖ₑ * T * X
  calc
    _ ≤ mass (row z-row z₀) + mass (row z₀) := hSplit
    _ ≤ B₀ * (13*T) * X + B₀ * T * X := add_le_add hD' hG'
    _ = _ := by
      dsimp only [B₀]
      calc
        _ = (32*13+32) * C * ‖orderFactor‖ₑ * T * X := by ring
        _ = _ := by norm_num

end TiltedIsing.Impl.Reference.Packet7R1
