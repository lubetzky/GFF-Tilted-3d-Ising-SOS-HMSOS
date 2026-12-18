-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTupleDifference
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import Mathlib.Tactic

/-! # The geometric bound for changed retained subsets before the terminal contact -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A change of the prescribed ratio in a connected tuple preserves its
untrimmed engineering weight and pays the order polynomial once. -/
theorem selectedPositionPlaneConnectedTuple_untrimmedRatioDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ),
        0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation) < ⊤) →
        let ν z (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource U inputScale orderFactor
        (∑' K : NativePositionRetainedSubset f β,
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν z K - ν z' K).variation) ≤
          ENNReal.ofReal (R^2 / R^m) * ‖orderFactor‖ₑ * ENNReal.ofReal θ^r *
          ENNReal.ofReal ((5*r+8) * ‖z-z'‖) *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
              ∂((inputScale k ^ (f k/2)) • U k).variation) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringDifference_of_inputMass P
  let θ := B / Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap r m f src β hr root dirs hDirs hSlots keepSource U
    inputScale orderFactor a A ha hReserve hWin ν
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ a + 4 * Real.sqrt Γ).trans hReserve
  have hSources : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  let Win (k : Fin (r+1)) := ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U k).variation
  let w (k : Fin (r+1)) := ‖inputScale k ^ (f k/2)‖ₑ * Win k
  let α := ENNReal.ofReal ((r.factorial : ℝ)⁻¹)
  let E := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
  let Pwr := R^2 * ∏ k, (Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k) + src k) / R^2
  let Q := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k))
  let S := ENNReal.ofReal ((5*r+8) * ‖z-z'‖)
  let F := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k/2)
  have hNorm : ‖(r.factorial : ℂ)⁻¹‖ₑ = α := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hProd : ‖∏ k, inputScale k ^ (f k/2)‖ₑ =
      ∏ k, ‖inputScale k ^ (f k/2)‖ₑ := by
    simp only [← ofReal_norm, norm_prod]
    exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)
  have hInput : (∏ k, Win k) * ‖F‖ₑ = ‖orderFactor‖ₑ * α * ∏ k, w k := by
    dsimp only [F, w]
    rw [enorm_mul, enorm_mul, hNorm, hProd, Finset.prod_mul_distrib]
    ac_rfl
  have hScale : E = (R^m)⁻¹ * Pwr := by
    unfold Pwr
    rw [← plane_tuple_engineering_scale f (fun k => ordinaryJetOrder (dirs k)) src R hR hSources]
    simp only [E]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  have hPrice (k : Fin (r+1)) : w k =
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂((inputScale k ^ (f k/2)) • U k).variation := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, ← enorm_eq_nnnorm]
  calc
    _ ≤ (∏ k, Win k) * (‖F‖ₑ * ENNReal.ofReal E) * Q * S :=
      hTuple i g j z z' hg hz hz' κ hκ hcap β hr root dirs hDirs hSlots keepSource U
        inputScale orderFactor a A ha hReserve hWin
    _ = ENNReal.ofReal (R^m)⁻¹ * ‖orderFactor‖ₑ *
        (α * ((∏ k, w k) * (ENNReal.ofReal Pwr * Q))) * S := by
      rw [← mul_assoc (∏ k, Win k), hInput, hScale, ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ ≤ ENNReal.ofReal (R^m)⁻¹ * ‖orderFactor‖ₑ *
        (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) * w k) * S :=
      mul_le_mul' (mul_le_mul' le_rfl
        (plane_order_geom hr f (fun k => ordinaryJetOrder (dirs k) + src k) R A θ hR hA hθ.le w)) le_rfl
    _ = _ := by
      let X := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
        R^(ordinaryJetOrder (dirs k) + src k) / R^2) * w k
      change ENNReal.ofReal (R^m)⁻¹ * ‖orderFactor‖ₑ *
          (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r * X) * S = _
      have hx : X = ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
          R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
          (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂((inputScale k ^ (f k/2)) • U k).variation) := by simp only [X, hPrice]
      rw [← hx]
      change _ = ENNReal.ofReal (R^2 / R^m) * ‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^r * S * X
      rw [div_eq_inv_mul (R^2), ENNReal.ofReal_mul (q := R^2) (by positivity)]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
