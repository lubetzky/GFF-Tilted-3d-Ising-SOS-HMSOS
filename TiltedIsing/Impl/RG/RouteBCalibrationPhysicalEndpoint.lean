-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalEndpointReserve
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale
import TiltedIsing.Impl.RG.RouteBNativeEndpointPin
import Mathlib.Tactic

/-! # Complete native source endpoint on the projected run -/

public section

open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem allOrderEndpointMass_scaledRadius {D : KernelChart}
    (Y : Item5PrescribedExpansion D) {ell : ℝ} (hell : 0 ≤ ell) {κ b s ρ : ℝ} :
    item5EndpointMass (Item5Expansion.positiveWords (Y.routeBAllOrderScale ell).initial) κ b s ρ ≤
      item5EndpointMass (Item5Expansion.positiveWords Y.initial) κ b s (ρ * ell) := by
  unfold item5EndpointMass
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [mul_pow, ENNReal.ofReal_mul' (pow_nonneg hell _), mul_assoc]
  gcongr 1
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  unfold jointSectorMass
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun y => ?_
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun a =>
    ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hell _)]
  apply ENNReal.ofReal_le_ofReal
  have hNorm : ‖Item5Expansion.positiveWords (Y.routeBAllOrderScale ell).initial
      (List.ofFn e.val) n a x‖ = ell ^ (m+1) *
      ‖Item5Expansion.positiveWords Y.initial (List.ofFn e.val) n a x‖ := by
    rw [List.ofFn_succ]
    simp only [Item5Expansion.positiveWords, Item5PrescribedExpansion.routeBAllOrderScale,
      List.length_ofFn, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hell]
  rw [hNorm, ← mul_assoc (ell^(m+1)), ← mul_assoc (ell^(m+1)), ← mul_assoc (ell^(m+1)),
    ← mul_assoc (ell^(m+1))]

/-- A single positive source radius fits the chosen positive endpoint price at
the chosen Item 5 weights, retaining every source order on the projected
physical expansion. -/
theorem packet9RouteBProjected_allOrderEndpointMass_of_corrected
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0}
    (hCorrected : P188.Corrected T a c K r) (hr : 0 < r)
    {κ b ρ E : ℝ} (hκ : 0 ≤ κ) (hb₀ : 0 < b) (hρ : 0 < ρ) (hE : 0 < E) :
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    ∃ scale > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ scale →
      item5EndpointMass (Item5Expansion.positiveWords
        ((packet8NativeRunYPhysical T).withoutLocalMass.routeBAllOrderScale ell).initial)
          κ b s ρ ≤ ENNReal.ofReal E := by
  intro s hs₁ ha hc
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let θ := min 1 ((r : ℝ) / (ρ * s))
  have hθ : 0 < θ := lt_min one_pos (div_pos hr' (mul_pos hρ hs))
  have hθr : (ρ * θ) * s ≤ (r : ℝ) := by
    have h := (le_div_iff₀ (mul_pos hρ hs)).mp (min_le_right (1 : ℝ) ((r : ℝ) / (ρ * s)))
    linarith only [(show ρ * θ * s = θ * (ρ * s) by ring), h]
  let Y := (packet8NativeRunYPhysical T).withoutLocalMass
  let B := max 1 ((s ^ 2)⁻¹ * (K.val * (d + (r : ℝ))))
  have hB : 0 < B := one_pos.trans_le (le_max_left ..)
  have hMass := packet8NativeRunY_initialEndpointMass_of_corrected T hCorrected
    T.routeB_correctedSource_translation hκ hb₀ (mul_pos hρ hθ) hs₁ ha hc hθr
  have hUV : item5EndpointMass (Item5Expansion.positiveWords (Y.routeBAllOrderScale θ).initial)
      κ b s ρ ≤ ENNReal.ofReal B :=
    (allOrderEndpointMass_scaledRadius Y hθ.le).trans
      (hMass.trans (ENNReal.ofReal_le_ofReal (le_max_right ..)))
  refine ⟨θ * min 1 (E / B), mul_pos hθ (lt_min one_pos (div_pos hE hB)), ?_⟩
  intro ell hell hle
  let q := ell / θ
  have hq : 0 < q := div_pos hell hθ
  have hqθ : q * θ = ell := div_mul_cancel₀ _ hθ.ne'
  have hqLe : q ≤ min 1 (E / B) := (div_le_iff₀ hθ).mpr (by simpa only [mul_comm θ] using hle)
  have hNorm : ‖(q : ℂ)‖ = q := by simp [abs_of_pos hq]
  have hInitial : ((Y.routeBAllOrderScale θ).routeBAllOrderScale q).initial =
      (Y.routeBAllOrderScale ell).initial := by
    funext e n a x
    simp only [Item5PrescribedExpansion.routeBAllOrderScale, ← mul_assoc, ← mul_pow,
      ← Complex.ofReal_mul, hqθ]
  change item5EndpointMass (Item5Expansion.positiveWords (Y.routeBAllOrderScale ell).initial)
    κ b s ρ ≤ _
  rw [← hInitial]
  refine ((Y.routeBAllOrderScale θ).routeBAllOrderScale_initial_mass_le q
    (hNorm.trans_le (hqLe.trans (min_le_left ..))) hb₀.le hs).trans ?_
  rw [hNorm]
  calc
    _ ≤ ENNReal.ofReal q * ENNReal.ofReal B := mul_le_mul' le_rfl hUV
    _ ≤ ENNReal.ofReal E := by
      rw [← ENNReal.ofReal_mul hq.le]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hB).mp (hqLe.trans (min_le_right ..)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
