-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerWeightedDefect
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementBound
import Mathlib.Tactic

/-! # Oriented sampler defects with Taylor patch moments

The same diameter budget used for a Taylor replacement pays its
first or second displacement moment and the enlarged support.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- A single Taylor patch using the signed planar sampler difference
has the same weighted anchor envelope as the original patch, with
an extra inverse-square period factor. Coordinates are in current
shell units, so the output diameter is measured at half scale. -/
theorem norm_taylorSamplingProfile_orientedPatchDefect_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∃ K : ℝ, 0 < K ∧
      ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ (x y u : ℝ × ℝ)
        (X : Set (AddCircle ℓ × AddCircle ℓ)), Bornology.IsBounded X →
        taylorTorusPoint ℓ x ∈ X → taylorTorusPoint ℓ y ∈ X →
        ∀ (plus : Bool) (w : ℝ → ℂ), (∀ τ ∈ Set.Icc 0 1, ‖w τ‖ ≤ 1) →
        ∀ r : ℕ, r ≤ 2 →
        let d := nearestTaylorDisplacement ℓ (y-x)
        let a := taylorTorusPoint ℓ x
        let f := taylorTorusPoint ℓ u
        let Δ := fun q => torusProbeKernel c0 ℓ (taylorSamplingProfile c0) q -
          imageSign (nearestTaylorPeriod ℓ q) * shellInverseFourierInterpolation
            (taylorSamplingProfile c0) (nearestTaylorDisplacement ℓ q)
        (‖d‖ / 2)^r * Real.exp (κ * Real.sqrt (Metric.diam (insert f X) / 2)) *
          ‖∫ τ : ℝ in 0..1, w τ * Δ (if plus then -(u - (x+τ • d)) else u - (x+τ • d))‖ ≤
          K / ℓ^2 * (1 / 2 : ℝ)^r * Real.exp (κ * Real.sqrt (Metric.diam X)) *
            Real.exp (-(κ / 16) * Real.sqrt (dist a f / 2)) := by
  obtain ⟨A,b,hA,hb,hrow⟩ := norm_taylorSamplingProfile_sub_lift_weighted_le c0 hc
  refine ⟨b/2,half_pos hb,?_⟩
  intro κ hκ
  obtain ⟨C,hC,hdiam⟩ := taylorDiameterWeight_succ_moment_anchor_le κ hκ.1
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro ℓ hℓ x y u X hX hx hy plus w hw r hr d a f Δ
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  let W := (‖d‖ / 2)^r * Real.exp (κ * Real.sqrt (Metric.diam (insert f X) / 2))
  let E := Real.exp (κ / 16 * Real.sqrt (dist a f / 2))
  let B := C*A/ℓ^2 * (1/2 : ℝ)^r * Real.exp (κ * Real.sqrt (Metric.diam X))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hE : 0 < E := Real.exp_pos _
  change W * ‖∫ τ : ℝ in 0..1, w τ * Δ (if plus then -(u - (x+τ • d)) else u - (x+τ • d))‖ ≤
    B * Real.exp (-(κ/16) * Real.sqrt (dist a f / 2))
  rw [neg_mul, Real.exp_neg]
  change _ ≤ B * E⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hE]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun τ => (W * E) • (w τ * Δ (if plus then -(u - (x+τ • d)) else u - (x+τ • d))))
    (C := B) (by
      intro τ hτ
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have ht : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le,hτ.2⟩
      let p := taylorTorusPoint ℓ (x + τ • d)
      have hg := taylorTorusPoint_segment_dist_le hℓp x y ht
      have hgeom := hdiam hX (u := f) hx hy ht hg.1 hg.2 (s := 1) zero_le_one r hr
      rw [dist_taylorTorusPoint hℓp x y, ← norm_nearestTaylorDisplacement hℓp] at hgeom
      have hgeom' : W * E ≤ C * (1/2 : ℝ)^r * Real.exp (κ * Real.sqrt (Metric.diam X)) *
          Real.exp (17*κ/16 * Real.sqrt (dist f p / 2)) := by
        have hhalf (l : ℝ) : (1/2 : ℝ) * l = l/2 := by ring
        simpa only [W,E,one_mul,hhalf,mul_comm (1/2 : ℝ) ‖d‖] using hgeom
      have hp : quotientRadius ℓ (u - (x+τ • d)) = dist f p := by
        rw [dist_comm f p]
        exact (dist_taylorTorusPoint hℓp _ _).symm
      have hrow' := hrow hℓ (if plus then -(u - (x+τ • d)) else u - (x+τ • d))
      change ‖Δ (if plus then -(u - (x+τ • d)) else u - (x+τ • d))‖ * Real.exp (b * Real.sqrt _) ≤ A / ℓ^2 at hrow'
      have hp' : quotientRadius ℓ (if plus then -(u - (x+τ • d)) else
          u - (x+τ • d)) = dist f p := by
        cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, quotientRadius,
          Prod.fst_neg, Prod.snd_neg, circDist_neg] at * <;> exact hp
      rw [hp', ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hrow'
      have hdec : 17*κ/16 * Real.sqrt (dist f p / 2) ≤ b * Real.sqrt (dist f p) := by
        exact mul_le_mul (by linarith [hκ.2])
          (Real.sqrt_le_sqrt (div_le_self dist_nonneg (by norm_num))) (Real.sqrt_nonneg _) hb.le
      have hcomp : Real.exp (17*κ/16 * Real.sqrt (dist f p/2)) *
          Real.exp (-b * Real.sqrt (dist f p)) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        linarith
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hW hE.le), norm_mul]
      calc
        _ ≤ (C * (1/2 : ℝ)^r * Real.exp (κ * Real.sqrt (Metric.diam X)) *
            Real.exp (17*κ/16 * Real.sqrt (dist f p/2))) *
            ((A/ℓ^2) * Real.exp (-b * Real.sqrt (dist f p))) :=
          mul_le_mul hgeom' ((mul_le_of_le_one_left (norm_nonneg _) (hw τ ht)).trans hrow')
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = B * (Real.exp (17*κ/16 * Real.sqrt (dist f p/2)) *
            Real.exp (-b * Real.sqrt (dist f p))) := by dsimp only [B]; ring
        _ ≤ B := mul_le_of_le_one_right (by dsimp only [B]; positivity) hcomp)
  rw [intervalIntegral.integral_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hW hE.le)] at hI
  simpa only [sub_zero, abs_one, mul_one, mul_assoc, mul_comm E] using hI

end TiltedIsing.Impl.Reference.GMT20Parameters
