-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteConnectedTuple
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 GMT20Parameters Packet7R1

private theorem rootedConnected_engineeringWeight_le {r : ℕ} (hr : 0 < r)
    (f k : Fin (r+1) → ℕ) (R A θ : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (w : Fin (r+1) → ℝ≥0∞) (orderFactor : ℂ) (inputScale : Fin (r+1) → ℂ) :
    (∏ i, w i) *
      (‖orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i^(f i/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r))) *
      ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i)) ≤
    ‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^r *
      ((ENNReal.ofReal (A^(f 0) * (Real.sqrt R)^(f 0) * R^(k 0)) *
        (‖inputScale 0^(f 0/2)‖ₑ * w 0)) *
      ∏ i : Fin r, ENNReal.ofReal (A^(f i.succ) * (Real.sqrt R)^(f i.succ) *
        R^(k i.succ) / R^2) * (‖inputScale i.succ^(f i.succ/2)‖ₑ * w i.succ)) := by
  let W (i : Fin (r+1)) := ‖inputScale i^(f i/2)‖ₑ * w i
  let E := (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r)
  let P (i : Fin (r+1)) := ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) * W i
  let X := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))
  let F := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i^(f i/2)
  let α := ENNReal.ofReal ((r.factorial : ℝ)⁻¹)
  have hScale : E = R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i) / R^2 := by
    simpa only [pow_zero, one_mul, Nat.add_zero] using
      plane_tuple_engineering_scale (m := 0) f k (fun _ => 0) R hR (by simp)
  have hNorm : ‖(r.factorial : ℂ)⁻¹‖ₑ = α := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hProd : ‖∏ i, inputScale i^(f i/2)‖ₑ =
      ∏ i, ‖inputScale i^(f i/2)‖ₑ := by
    simp only [← ofReal_norm, norm_prod]
    exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)
  have hInput : (∏ i, w i) * ‖F‖ₑ = ‖orderFactor‖ₑ * α * ∏ i, W i := by
    dsimp only [F, W]
    rw [enorm_mul, enorm_mul, hNorm, hProd, Finset.prod_mul_distrib]
    ac_rfl
  have hRoot : ENNReal.ofReal (R^2) * P 0 =
      ENNReal.ofReal (A^(f 0) * (Real.sqrt R)^(f 0) * R^(k 0)) * W 0 := by
    dsimp only [P]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm (R^2), div_mul_cancel₀ _ (by positivity)]
  change (∏ i, w i) * (‖F‖ₑ * ENNReal.ofReal E) * X ≤ _
  calc
    _ = ‖orderFactor‖ₑ * (α * ((∏ i, W i) * (ENNReal.ofReal E * X))) := by
      rw [← mul_assoc, hInput]
      ac_rfl
    _ ≤ ‖orderFactor‖ₑ * (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r * ∏ i, P i) := by
      rw [hScale]
      exact mul_le_mul' le_rfl (plane_order_geom hr f k R A θ hR hA hθ W)
    _ = _ := by
      rw [Fin.prod_univ_succ]
      calc
        _ = ‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^r *
            ((ENNReal.ofReal (R^2) * P 0) * ∏ i : Fin r, P i.succ) := by ac_rfl
        _ = _ := by rw [hRoot]

/-- Positive ordinary orders are geometric after the rooted child is
charged with its own engineering mass and each freely translated
ordinary child pays its area-normalized mass. -/
theorem selectedWardAbsoluteConnectedTuple_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 0 < L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} (_hr : 0 < r)
        (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (ρ A : ℝ), 0 ≤ ρ →
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let row (K : NativePositionRetainedSubset f β) :=
          K.coefficient (wardAbsoluteShellGeometry D g j L) 0 dirs keepSource U
            inputScale orderFactor
        let W (i : Fin (r+1)) := ‖inputScale i^(f i/2)‖ₑ *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
        (∀ K, IsFiniteMeasure (row K).variation) ∧
          (∑' K, rootedJetMass T κ ρ (R/2) (K.directions dirs) (row K)) ≤
          ‖orderFactor‖ₑ * ENNReal.ofReal θ^r *
            ((ENNReal.ofReal (A^(f 0) * (Real.sqrt R)^(f 0) *
              R^(ordinaryJetOrder (dirs 0))) * W 0) *
              ∏ i : Fin r, ENNReal.ofReal (A^(f i.succ) * (Real.sqrt R)^(f i.succ) *
                R^(ordinaryJetOrder (dirs i.succ)) / R^2) * W i.succ) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuple⟩ := selectedWardAbsoluteConnectedTuple_mass_le P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ _ κ hκ hcap r m f src hr β dirs hDirs
    keepSource inputScale orderFactor ρ A hρ hRes U _ row W
  obtain ⟨hFin, hMass⟩ := hTuple i g j hz L hL κ hκ hcap hr β 0 dirs hDirs
    keepSource inputScale orderFactor ρ A hρ hRes U
  have hA : 0 ≤ A := (by positivity : 0 ≤ ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ).trans hRes
  have hR : 0 < R := by dsimp only [R]; positivity
  exact ⟨hFin, hMass.trans (rootedConnected_engineeringWeight_le hr f
    (fun i => ordinaryJetOrder (dirs i)) R A θ hR hA hθ.le
    (fun i => ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation)
    orderFactor inputScale)⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
