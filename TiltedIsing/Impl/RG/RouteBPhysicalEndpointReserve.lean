-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceScale
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYEndpointMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
import TiltedIsing.Impl.RG.RouteBNativeEndpointPin

/-! # A positive common source scale at the fixed native endpoint prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Scaling each source by the same factor changes the source radius
by that factor. The two retained orders use their actual exponents. -/
theorem routeBSourceEndpoint_mass_le_at_scaled_radius
    (U : PosWord → Raw) {ell κ b s ρ : ℝ} (hEll : 0 ≤ ell) (hb : 0 ≤ b) (hs : 0 < s) :
    item5EndpointMass (Item5Expansion.positiveWords (routeBSourceEndpoint (ell : ℂ) U)) κ b s ρ ≤
      item5EndpointMass (Item5Expansion.positiveWords U) κ b s (ρ * ell) := by
  unfold item5EndpointMass
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [mul_pow, ENNReal.ofReal_mul' (pow_nonneg hEll _), mul_assoc]
  gcongr 1
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  unfold jointSectorMass
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun y => ?_
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun a =>
    ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hEll _)]
  apply ENNReal.ofReal_le_ofReal
  have hNorm : ‖Item5Expansion.positiveWords (routeBSourceEndpoint (ell : ℂ) U)
      (List.ofFn e.val) n a x‖ ≤ ell ^ (m+1) *
      ‖Item5Expansion.positiveWords U (List.ofFn e.val) n a x‖ := by
    rw [List.ofFn_succ]
    simp only [Item5Expansion.positiveWords, routeBSourceEndpoint, List.length_ofFn]
    split_ifs
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hEll]
    · simp only [norm_zero]
      positivity
  rw [← mul_assoc (ell^(m+1)), ← mul_assoc (ell^(m+1)), ← mul_assoc (ell^(m+1)),
    ← mul_assoc (ell^(m+1))]
  gcongr

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

/-- At fixed spatial and degree prices the corrected native endpoint
fits any positive Item 5 endpoint budget for all sufficiently small
positive common source scales. The chosen Item 5 radius is kept fixed. -/
theorem packet8RouteBPhysical_scaledEndpointMass_of_corrected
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
        ((packet8NativeRunYPhysical T).routeBScale ell).initial) κ b s ρ ≤ ENNReal.ofReal E := by
  intro s hs₁ ha hc
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let U := (packet8NativeRunYPhysical T).initial
  let θ := min 1 ((r : ℝ) / (ρ * s))
  let B := (s ^ 2)⁻¹ * (K.val * (d + (r : ℝ)))
  have hθ : 0 < θ := lt_min zero_lt_one (div_pos hr' (mul_pos hρ hs))
  have hθr : (ρ * θ) * s ≤ (r : ℝ) := by
    have h := (le_div_iff₀ (mul_pos hρ hs)).mp (min_le_right (1 : ℝ) ((r : ℝ) / (ρ * s)))
    linarith only [(show ρ * θ * s = θ * (ρ * s) by ring), h]
  have hU : item5EndpointMass (Item5Expansion.positiveWords U) κ b s (ρ * θ) ≤
      ENNReal.ofReal B :=
    packet8NativeRunY_initialEndpointMass_of_corrected T hCorrected
      T.routeB_correctedSource_translation hκ hb₀ (mul_pos hρ hθ) hs₁ ha hc hθr
  let M := max 1 B
  let scale := θ * min 1 (E / M)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨scale, mul_pos hθ (lt_min zero_lt_one (div_pos hE hM)), ?_⟩
  intro ell hell hle
  let q := ell / θ
  have hq : 0 < q := div_pos hell hθ
  have hqθ : q * θ = ell := div_mul_cancel₀ _ hθ.ne'
  have hqBound : q ≤ min 1 (E / M) := by
    apply (div_le_iff₀ hθ).mpr
    simpa only [scale, mul_comm] using hle
  have hComp : routeBSourceEndpoint (ell : ℂ) U =
      routeBSourceEndpoint (q : ℂ) (routeBSourceEndpoint (θ : ℂ) U) := by
    funext e n a x
    by_cases he : e.2.length ≤ 1
    · have hℂ : (ell : ℂ) = (q : ℂ) * (θ : ℂ) := by exact_mod_cast hqθ.symm
      simp only [routeBSourceEndpoint, ite_eq_left he, hℂ, mul_pow, mul_assoc]
    · simp only [routeBSourceEndpoint, ite_eq_right he]
  have hNorm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact hqBound.trans (min_le_left _ _)
  have hBnd : q * M ≤ E := (le_div_iff₀ hM).mp (hqBound.trans (min_le_right _ _))
  change item5EndpointMass (Item5Expansion.positiveWords (routeBSourceEndpoint (ell : ℂ) U))
    κ b s ρ ≤ _
  rw [hComp]
  refine (routeBSourceEndpoint_mass_le _ hNorm _ hb₀.le hs).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have hUV : item5EndpointMass
      (Item5Expansion.positiveWords (routeBSourceEndpoint (θ : ℂ) U)) κ b s ρ ≤
      ENNReal.ofReal M :=
    (routeBSourceEndpoint_mass_le_at_scaled_radius U hθ.le hb₀.le hs).trans
      (hU.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  calc
    _ ≤ ENNReal.ofReal q * ENNReal.ofReal M := mul_le_mul' le_rfl hUV
    _ ≤ ENNReal.ofReal E := by
      rw [← ENNReal.ofReal_mul hq.le]
      exact ENNReal.ofReal_le_ofReal hBnd

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

