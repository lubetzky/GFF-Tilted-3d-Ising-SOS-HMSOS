-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterCap
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import Mathlib.Tactic

/-! # The chart weight against the decay of the plane-exit cap

The chart weight `finiteVolumeJetChartWeight Γ κ ρ scale` carries the factor
`exp (κ * sqrt (scale * diam))`, where `diam` is the quotient diameter of the pinned positions.
On the torus of the window the diameter is at most `DH * T.scale` (the named geometric input
`UVPlaneTorusDiameterBound`), whence the factor is at most `exp (κ * sqrt DH * sqrt (T.scale * scale))`
and it competes with the decay `exp (-(rr / 4) * sqrt (T.scale * scale))`,
`rr = (c / 2) * sqrt (1 / (24 * H))`, of `uvPlaneExitCapBound`. The product keeps the rate `rr / 8`
as soon as `16 * sqrt (24 * H) * sqrt DH * κ ≤ c`
(`uvPlaneExit_chartWeight_absorb`); the provider returns the cap with `Λ * (κ + space) ≤ cx` for a
constant `Λ` given first, to be instantiated at `Λ = 16 * sqrt (24 * H) * sqrt DH`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The geometric input: on tori of shape norm at most `H` the quotient diameter of every pinned
tuple of the period lattice is at most `DH` times the scale. -/
@[expose] def UVPlaneTorusDiameterBound (H DH : ℝ) : Prop :=
  ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → ∀ {n : ℕ}
    (x : Fin n → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T),
    finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T) x ≤ DH * (T.scale : ℝ)

/-- **The rate condition on the chart exponent.** If the diameter `D` is at most `DH * τ` and
`16 * sqrt (24 * H) * sqrt DH * κc ≤ c`, the chart factor `exp (κc * sqrt (s * D))` costs at most
half of the decay rate `rr / 4` of the cap, `rr = (c / 2) * sqrt (1 / (24 * H))`. -/
theorem uvPlaneExit_chartWeight_absorb {H c κc DH D τ s : ℝ} (hH : 0 < H) (hDH : 0 ≤ DH)
    (hκc : 0 ≤ κc) (hD : D ≤ DH * τ) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (hΛ : (16 * Real.sqrt (24 * H) * Real.sqrt DH) * κc ≤ c) :
    Real.exp (κc * Real.sqrt (s * D)) *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s)) ≤
      Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 4) * Real.sqrt (τ * s)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set r : ℝ := Real.sqrt (24 * H) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hinv : Real.sqrt (1 / (24 * H)) = 1 / r := by
    rw [hr, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsD : Real.sqrt (s * D) ≤ Real.sqrt DH * Real.sqrt (τ * s) := by
    rw [← Real.sqrt_mul hDH]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hD hs]
  have hκ : κc * Real.sqrt DH ≤ c / (16 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hΛ]
  have hT0 : 0 ≤ Real.sqrt (τ * s) := Real.sqrt_nonneg _
  have key : κc * Real.sqrt (s * D) ≤
      (((c / 2) * Real.sqrt (1 / (24 * H))) / 2 / 4) * Real.sqrt (τ * s) := by
    calc κc * Real.sqrt (s * D) ≤ κc * (Real.sqrt DH * Real.sqrt (τ * s)) :=
          mul_le_mul_of_nonneg_left hsD hκc
      _ = (κc * Real.sqrt DH) * Real.sqrt (τ * s) := by ring
      _ ≤ (c / (16 * r)) * Real.sqrt (τ * s) := mul_le_mul_of_nonneg_right hκ hT0
      _ = (((c / 2) * Real.sqrt (1 / (24 * H))) / 2 / 4) * Real.sqrt (τ * s) := by
          rw [hinv]
          field_simp
          ring
  nlinarith [key, hT0]

/-- The constant factor of `uvPlaneExitCapBound`, independent of `β` and of the torus scale. -/
@[expose] noncomputable def uvPlaneExitCapConst (H M s c t Wu : ℝ) : ℝ :=
  Wu * ((19 + 48 * (H / (2 * s)) ^ 2 *
        (2 / ((c / 2) * Real.sqrt (1 / (24 * H)))) ^ 4) *
      (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
        Real.sqrt (firstIntegrationLatticeLength z))) *
      (1179792 * M / (t ^ 4 * (min 1 s) ^ 8)))

theorem uvPlaneExitCapConst_nonneg {H M s c t Wu : ℝ} (hM : 0 ≤ M) (hWu : 0 ≤ Wu) :
    0 ≤ uvPlaneExitCapConst H M s c t Wu := by
  unfold uvPlaneExitCapConst
  have h1 : 0 ≤ 19 + 48 * (H / (2 * s)) ^ 2 * (2 / ((c / 2) * Real.sqrt (1 / (24 * H)))) ^ 4 := by
    positivity
  have h2 : 0 ≤ ∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
      Real.sqrt (firstIntegrationLatticeLength z)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have h3 : 0 ≤ 1179792 * M / (t ^ 4 * (min 1 s) ^ 8) := by
    have : 0 ≤ t ^ 4 * (min 1 s) ^ 8 := by positivity
    positivity
  positivity

/-- **The cap in the shape of the consumer.** With `δ = coefficientRgMovingScale Cd cd β`, for
`Bmark ≤ Cd`, `cd ≤ cr` and `β ≥ 0`, the cap is at most
`(uvPlaneExitCapConst * (Cr / Bmark)) * δ * exp (-(rr / 4) * sqrt (τ * s))`. -/
theorem uvPlaneExitCapBound_le_consumer {H M s c t Cr cr Wu Bmark Cd cd β τ : ℝ} (hM : 0 ≤ M)
    (hWu : 0 ≤ Wu) (hCr : 0 ≤ Cr) (hB : 0 < Bmark) (hCd : Bmark ≤ Cd) (hcd : cd ≤ cr)
    (hβ : 0 ≤ β) :
    uvPlaneExitCapBound H M s c t Cr cr Wu β τ ≤
      (uvPlaneExitCapConst H M s c t Wu * (Cr / Bmark)) * coefficientRgMovingScale Cd cd β *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s)) := by
  have hK := uvPlaneExitCapConst_nonneg (H := H) (s := s) (c := c) (t := t) hM hWu
  have hR := uvPlaneExit_rate_le_movingScale hCr hB hCd hcd hβ
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hK)
    (Real.exp_pos (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s))).le
  calc uvPlaneExitCapBound H M s c t Cr cr Wu β τ
      = uvPlaneExitCapConst H M s c t Wu * (Cr * Real.exp (-cr * Real.rpow β (2 / 5))) *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s)) := rfl
    _ ≤ uvPlaneExitCapConst H M s c t Wu * ((Cr / Bmark) * coefficientRgMovingScale Cd cd β) *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s)) := h
    _ = _ := by ring

/-- **The weighted cap.** Combining the chart factor with the cap in the shape of the consumer:
under the rate condition, `exp (κc * sqrt (s * D)) * uvPlaneExitCapBound` is at most the constant times
`δ * exp (-(rr / 8) * sqrt (τ * s))`. -/
theorem uvPlaneExit_weightedCapBound_le {H M s c t Cr cr Wu Bmark Cd cd β τ κc DH D : ℝ}
    (hH : 0 < H) (hM : 0 ≤ M) (hWu : 0 ≤ Wu) (hCr : 0 ≤ Cr) (hB : 0 < Bmark) (hCd : Bmark ≤ Cd)
    (hcd : cd ≤ cr) (hβ : 0 ≤ β) (hDH : 0 ≤ DH) (hκc : 0 ≤ κc) (hD : D ≤ DH * τ) (hs : 0 ≤ s)
    (hτ : 0 ≤ τ) (hΛ : (16 * Real.sqrt (24 * H) * Real.sqrt DH) * κc ≤ c) :
    Real.exp (κc * Real.sqrt (s * D)) * uvPlaneExitCapBound H M s c t Cr cr Wu β τ ≤
      (uvPlaneExitCapConst H M s c t Wu * (Cr / Bmark)) * coefficientRgMovingScale Cd cd β *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 4) * Real.sqrt (τ * s)) := by
  have hK := uvPlaneExitCapConst_nonneg (H := H) (s := s) (c := c) (t := t) hM hWu
  have hδ : 0 ≤ coefficientRgMovingScale Cd cd β := by
    unfold coefficientRgMovingScale
    have : 0 ≤ Cd := hB.le.trans hCd
    positivity
  have h1 := uvPlaneExitCapBound_le_consumer (H := H) (M := M) (s := s) (c := c) (t := t)
    (Cr := Cr) (cr := cr) (Wu := Wu) (Bmark := Bmark) (Cd := Cd) (cd := cd) (β := β) (τ := τ)
    hM hWu hCr hB hCd hcd hβ
  have h2 := uvPlaneExit_chartWeight_absorb (H := H) (c := c) (κc := κc) (DH := DH) (D := D)
    (τ := τ) (s := s) hH hDH hκc hD hs hτ hΛ
  have hC : 0 ≤ (uvPlaneExitCapConst H M s c t Wu * (Cr / Bmark)) *
      coefficientRgMovingScale Cd cd β :=
    mul_nonneg (mul_nonneg hK (div_nonneg hCr hB.le)) hδ
  calc Real.exp (κc * Real.sqrt (s * D)) * uvPlaneExitCapBound H M s c t Cr cr Wu β τ
      ≤ Real.exp (κc * Real.sqrt (s * D)) * ((uvPlaneExitCapConst H M s c t Wu * (Cr / Bmark)) *
        coefficientRgMovingScale Cd cd β *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = ((uvPlaneExitCapConst H M s c t Wu * (Cr / Bmark)) * coefficientRgMovingScale Cd cd β) *
        (Real.exp (κc * Real.sqrt (s * D)) *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 2) * Real.sqrt (τ * s))) := by ring
    _ ≤ ((uvPlaneExitCapConst H M s c t Wu * (Cr / Bmark)) * coefficientRgMovingScale Cd cd β) *
        Real.exp (-((((c / 2) * Real.sqrt (1 / (24 * H))) / 2) / 4) * Real.sqrt (τ * s)) :=
        mul_le_mul_of_nonneg_left h2 hC

end TiltedIsing.Impl.RG.Packet3
