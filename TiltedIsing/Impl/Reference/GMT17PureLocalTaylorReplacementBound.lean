-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerPointwise
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameter
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageRows
import Mathlib.Tactic

/-! # Weighted bound on an individual Taylor replacement

The pointwise smooth sampler is averaged on the shortest segment.
The diameter weight at the next scale and the Taylor moment are paid
before taking that average. The remaining envelope is centered at the
original anchor and hence has both a bounded row and a bounded column.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory

variable (c0 : ℝ)

/-- Pay zero, one or two displacement moments and the output diameter by
the input diameter, leaving a positive decay rate at the input anchor.
The constants are uniform when the rescaled period is at least one. -/
theorem norm_fourierProbeRow_taylorTrim_average_le (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
      ∀ {N : ℕ}, 0 < N → ∀ (plus : Bool) (x y : ℝ × ℝ) (j : Fin N × Fin N)
        (X : Set (AddCircle L × AddCircle L)), Bornology.IsBounded X →
        taylorTorusPoint L x ∈ X → taylorTorusPoint L y ∈ X →
        ∀ w : ℝ → ℂ, Continuous w → (∀ τ ∈ Set.Icc 0 1, ‖w τ‖ ≤ 1) →
        ∀ r : ℕ, r ≤ 2 →
        let s := ((2 : ℝ)^k)⁻¹
        let d := nearestTaylorDisplacement L (y - x)
        let u := samplePoint L N j
        let m := taylorTrimCutoff c0 k
        ((s / 2) * ‖d‖)^r *
          Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert (taylorTorusPoint L u) X))) *
          ‖fourierProbeRow c0 L N plus (fun n =>
            let q := adaptedMode L n
            m q * signedProbePhase plus q x *
              (∫ τ : ℝ in 0..1, w τ * Complex.exp (directionalProbe plus d q * (τ : ℂ)))) j‖ ≤
        K * (1 / 2 : ℝ)^r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
          ((L / 2^k) / N)^2 *
          Real.exp (-(κ / 16) * Real.sqrt ((s / 2) * dist (taylorTorusPoint L x) (taylorTorusPoint L u))) := by
  obtain ⟨A, b, hA, hb, hrow⟩ := norm_fourierProbeRow_taylorTrimCutoff_le c0 hc
  refine ⟨b / 2, by positivity, ?_⟩
  intro κ hκ
  obtain ⟨C, hC, hdiam⟩ := taylorDiameterWeight_succ_moment_anchor_le κ hκ.1
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro k L hL N hN plus x y j X hX hx hy w hw hw1 r hr
  dsimp only
  let s := ((2 : ℝ)^k)⁻¹
  let d := nearestTaylorDisplacement L (y - x)
  let u := samplePoint L N j
  let a := taylorTorusPoint L x
  let f := taylorTorusPoint L u
  let m := taylorTrimCutoff c0 k
  let W := ((s / 2) * ‖d‖)^r * Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert f X)))
  let E := Real.exp (κ / 16 * Real.sqrt ((s / 2) * dist a f))
  let B := C * A * (1 / 2 : ℝ)^r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) * ((L / 2^k) / N)^2
  have hs : 0 < s := by dsimp [s]; positivity
  have hLpos : 0 < L := (show 0 < (2 : ℝ)^k by positivity).trans_le hL
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hE : 0 < E := Real.exp_pos _
  let R (τ : ℝ) := fourierProbeRow c0 L N plus (fun n =>
    m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) (x + τ • d)) j
  change W * _ ≤ B * Real.exp (-(κ / 16) * Real.sqrt ((s / 2) * dist a f))
  rw [fourierProbeRow_average_eq_integral c0 L N plus m x d w hw]
  change W * ‖∫ τ : ℝ in 0..1, w τ * R τ‖ ≤ _
  rw [show -(κ / 16) * Real.sqrt ((s / 2) * dist a f) =
    -(κ / 16 * Real.sqrt ((s / 2) * dist a f)) by ring, Real.exp_neg]
  change W * ‖∫ τ : ℝ in 0..1, w τ * R τ‖ ≤ B * E⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hE]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun τ => (W * E) • (w τ * R τ))
    (C := B) (by
      intro τ hτ
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
      let p := taylorTorusPoint L (x + τ • d)
      have hg := taylorTorusPoint_segment_dist_le hLpos x y hτ'
      have hgeom := hdiam hX (u := f) hx hy hτ' hg.1 hg.2 hs.le r hr
      rw [dist_taylorTorusPoint hLpos x y, ← norm_nearestTaylorDisplacement hLpos] at hgeom
      have hgeom' : W * E ≤ C * (1 / 2 : ℝ)^r *
          Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
          Real.exp (17 * κ / 16 * Real.sqrt ((s / 2) * dist f p)) := hgeom
      have hR := hrow k hL hN plus (x + τ • d) j
      rw [quotientRadius_div L _ (by positivity : 0 < (2 : ℝ)^k)] at hR
      have hp : quotientRadius L (u - (x + τ • d)) / (2 : ℝ)^k = s * dist f p := by
        rw [dist_comm f p]
        rw [show dist p f = quotientRadius L (u - (x + τ • d)) from
          dist_taylorTorusPoint hLpos (x + τ • d) u]
        dsimp [s]
        ring
      change ‖R τ‖ ≤ A * ((L / 2^k) / N)^2 *
        Real.exp (-b * Real.sqrt (quotientRadius L (u - (x + τ • d)) / (2 : ℝ)^k)) at hR
      rw [hp] at hR
      have hdec : 17 * κ / 16 * Real.sqrt ((s / 2) * dist f p) ≤
          b * Real.sqrt (s * dist f p) := by
        have hκ' : 17 * κ / 16 ≤ b := by linarith [hκ.2]
        exact mul_le_mul hκ' (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))
          (Real.sqrt_nonneg _) hb.le
      have hcomp : Real.exp (17 * κ / 16 * Real.sqrt ((s / 2) * dist f p)) *
          Real.exp (-b * Real.sqrt (s * dist f p)) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        linarith
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hW hE.le), norm_mul]
      calc
        _ ≤ (C * (1 / 2 : ℝ)^r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
            Real.exp (17 * κ / 16 * Real.sqrt ((s / 2) * dist f p))) *
            (A * ((L / 2^k) / N)^2 * Real.exp (-b * Real.sqrt (s * dist f p))) :=
          mul_le_mul hgeom' ((mul_le_of_le_one_left (norm_nonneg _) (hw1 τ hτ')).trans hR)
            (by positivity) (by positivity)
        _ = B * (Real.exp (17 * κ / 16 * Real.sqrt ((s / 2) * dist f p)) *
            Real.exp (-b * Real.sqrt (s * dist f p))) := by dsimp [B]; ring
        _ ≤ B := mul_le_of_le_one_right (by dsimp [B]; positivity) hcomp)
  rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hW hE.le)] at hi
  simpa only [sub_zero, abs_one, mul_one, mul_assoc, mul_comm E] using hi

end TiltedIsing.Impl.Reference.GMT20Parameters
