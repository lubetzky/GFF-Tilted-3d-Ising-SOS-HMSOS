-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionConnectedContactVariation
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import Mathlib.Tactic

/-! # Engineering units for pretrim contact bounds -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Conversion of the connected pretrim branching budget to a product of
incoming sector masses. The local coefficient estimate can use this
without paying for a Taylor trim or an outgoing weight. -/
theorem nativePositionConnectedContact_engineeringScale_le {r m : ℕ} (hr : 0 < r)
    (f k src : Fin (r+1) → ℕ) (hSources : m = ∑ i, src i)
    (R A θ : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (Win : Fin (r+1) → ℝ≥0∞) :
    (∏ i, Win i) *
      ((‖orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r))) *
        ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))) ≤
    ‖orderFactor‖ₑ * ENNReal.ofReal (R^2/R^m) * ENNReal.ofReal (2*θ)^r *
      ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i+src i) / R^2) *
        (‖inputScale i ^ (f i/2)‖ₑ * Win i) := by
  let w (i : Fin (r+1)) := ‖inputScale i ^ (f i/2)‖ₑ * Win i
  let α := ENNReal.ofReal ((r.factorial : ℝ)⁻¹)
  let E := (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r)
  let Pwr := R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i + src i) / R^2
  let Q := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))
  let X := ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i + src i) / R^2) * w i
  let o := ‖orderFactor‖ₑ
  let F := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)
  have hNorm : ‖(r.factorial : ℂ)⁻¹‖ₑ = α := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hProd : ‖∏ i, inputScale i ^ (f i/2)‖ₑ = ∏ i, ‖inputScale i ^ (f i/2)‖ₑ := by
    simp only [← ofReal_norm, norm_prod]
    exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)
  have hInput : (∏ i, Win i) * ‖F‖ₑ = o * α * ∏ i, w i := by
    dsimp only [F, o, w]
    rw [enorm_mul, enorm_mul, hNorm, hProd, Finset.prod_mul_distrib]
    ac_rfl
  have hE : ENNReal.ofReal E = ENNReal.ofReal ((R^m)⁻¹) * ENNReal.ofReal Pwr := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change E = (R^m)⁻¹ * Pwr
    have hScale : R^m * E = Pwr := plane_tuple_engineering_scale f k src R hR hSources
    rw [← hScale, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  have hDivide : ENNReal.ofReal (R^2/R^m) =
      ENNReal.ofReal (R^2) * ENNReal.ofReal ((R^m)⁻¹) := by
    exact ENNReal.ofReal_mul (by positivity)
  calc
    _ = ((∏ i, Win i) * ‖F‖ₑ) * (ENNReal.ofReal E * Q) := by
      dsimp only [F, E, Q]
      ac_rfl
    _ = (o * ENNReal.ofReal ((R^m)⁻¹)) *
        (α * ((∏ i, w i) * (ENNReal.ofReal Pwr * Q))) := by rw [hInput, hE]; ac_rfl
    _ ≤ (o * ENNReal.ofReal ((R^m)⁻¹)) * (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r * X) :=
      mul_le_mul' le_rfl (plane_order_geom hr f (fun i => k i + src i) R A θ hR hA hθ w)
    _ = _ := by
      change (o * ENNReal.ofReal ((R^m)⁻¹)) * (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r * X) =
        o * ENNReal.ofReal (R^2/R^m) * ENNReal.ofReal (2*θ)^r * X
      rw [hDivide]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
