-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.Reference.C3WardTestedTransfer
import Mathlib.Tactic

/-! # Original-chart density calibration of the C.3 Ward multiplier

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. Canonical fields carry
one inverse square root of the determinant and one inverse initial
density coefficient per label.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The initial outgoing readout of the same native diagonal insertion
and ordinary history, also at complex couplings. -/
noncomputable def packet7C3WardInitialDensity
    (G : AdaptedInfraredCutoffData) (g : ℂ) (ω : ℤˣ) : ℂ :=
  gmt20NativeRawSource (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) packet7Gaussian g ω ω 0 /
  gmt20NativeField (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) packet7Gaussian g 1

/-- On the real slice this is exactly the calibration of the R1 readout. -/
theorem packet7C3WardInitialDensity_real
    (G : AdaptedInfraredCutoffData) (g : ℝ) (ω : ℤˣ) :
    packet7C3WardInitialDensity G (g : ℂ) ω = packet7C3OutgoingDensity G g 0 ω := rfl

/-- Each labelled source has its own bare-density calibration in canonical
fields. The initial outgoing density is evaluated on the native restart. -/
noncomputable def packet7C3WardLabelCalibration
    (G : AdaptedInfraredCutoffData) (g : ℂ) (ω : ℤˣ) : ℂ :=
  (((packet7C3Parameters G).sqrtDisc : ℂ) * packet7C3WardInitialDensity G g ω)⁻¹

/-- The selected dispersion in canonical momentum units has one common
factor of the square root of the determinant. -/
theorem packet7C3WardDispersion_chart_eq_shellDispersion
    (P : GMT20Parameters) (ω : ℤˣ) (p : ℝ × ℝ) :
    P.dispersion ω (P.chart p) = (P.sqrtDisc : ℂ) *
      referenceDensityShellDispersion (decide (ω = 1)) p := by
  rw [P.dispersion_chart]
  rcases Int.units_eq_one_or ω with h | h <;>
    norm_num [h, referenceDensityShellDispersion, referenceDensityDiracDispersion,
      Complex.mul_re, Complex.mul_im]

/-- Both calibrated labels of the same chirality multiply the canonical
symbol by the inverse determinant and the inverse square of the initial
density. In the original momentum chart the chiral quotient is
`conj (Lₒ k) / Lₒ k`. The Ward parameter in the denominator is squared
exactly once. -/
theorem packet7C3WardSameMultiplier_calibrated
    (G : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (g : ℂ) (ω : ℤˣ) (p : ℝ × ℝ) :
    let A := packet7C3Parameters G
    let Δ := (A.discriminant : ℂ)
    let n := packet7C3WardInitialDensity G g ω
    let τ := -g / (((4 * Real.pi : ℝ) : ℂ) * Δ)
    let c := (((4 * Real.pi : ℝ) : ℂ) * Δ * n^2)⁻¹
    let L := A.dispersion ω (A.chart p)
    packet7C3WardLabelCalibration G g ω ^ 2 *
        packet7C3WardSameMultiplier P (g / Δ) (decide (ω = 1)) p =
      c / (1 - τ^2 * (P.adaptedPotentialFourier p)^2) * (star L / L) := by
  intro A Δ n τ c L
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let d := referenceDensityShellDispersion (decide (ω = 1)) p
  let v := P.adaptedPotentialFourier p
  let s : ℂ := (A.sqrtDisc : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr A.sqrtDisc_pos.ne'
  have hsΔ : s^2 = Δ := by
    rw [← Complex.ofReal_pow, A.sqrtDisc_sq]
  have hL : L = s * d := packet7C3WardDispersion_chart_eq_shellDispersion A ω p
  have hstars : star s = s := by exact Complex.conj_ofReal _
  have hratio : star L / L = star d / d := by
    rw [hL, star_mul, hstars, mul_comm (star d) s, mul_div_mul_left _ _ hs]
  have hτ : ((v * (g / Δ)) / b)^2 = τ^2 * v^2 := by
    dsimp only [τ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change (s*n)⁻¹ ^ 2 * ((star d / (b*d)) / (1 - ((v * (g / Δ)) / b)^2)) =
    (b * Δ * n^2)⁻¹ / (1 - τ^2 * v^2) * (star L / L)
  rw [hτ, hratio, ← hsΔ]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  ring

end TiltedIsing.Impl.Reference
