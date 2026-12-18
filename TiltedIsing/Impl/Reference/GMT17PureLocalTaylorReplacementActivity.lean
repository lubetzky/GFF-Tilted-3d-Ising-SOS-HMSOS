-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementExpansion
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementBound
import Mathlib.Tactic

/-! # Weighted activity of a coordinate replacement

The signed scalar in the exterior expansion pays for the new
derivative orders and the next-scale diameter. The remaining row is
positive and can be summed with the rooted Taylor anchor estimate.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

namespace TaylorReplacement

private noncomputable def intervalWeight : TaylorReplacement → ℝ → ℂ
  | .second => fun τ => 1 - (τ : ℂ)
  | _ => fun _ => 1

private theorem continuous_intervalWeight (R : TaylorReplacement) :
    Continuous R.intervalWeight := by
  cases R <;> unfold intervalWeight <;> fun_prop

private theorem norm_intervalWeight_le (R : TaylorReplacement) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ‖R.intervalWeight τ‖ ≤ 1 := by
  cases R with
  | first => simp [intervalWeight]
  | second =>
    change ‖1 - (τ : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
    linarith [hτ.1]
  | derivative => simp [intervalWeight]

private theorem row_eq_average (R : TaylorReplacement) (c0 L : ℝ) (N k : ℕ)
    (plus : Bool) (x d : ℝ × ℝ) (j : Fin N × Fin N) :
    R.row c0 L N k plus x d j = fourierProbeRow c0 L N plus (fun n =>
      let q := adaptedMode L n
      taylorTrimCutoff c0 k q * signedProbePhase plus q x *
        (∫ τ : ℝ in 0..1, R.intervalWeight τ * Complex.exp (directionalProbe plus d q * (τ : ℂ)))) j := by
  cases R <;> unfold row <;> congr 1 <;> funext n <;>
    simp [firstTaylorProbeMultiplier, secondTaylorProbeMultiplier, intervalWeight]

/-- Each signed coordinate contribution to a Taylor replacement is
controlled by the input diameter and the decaying anchor row, uniformly
in the shell index and in the square volume above the dyadic threshold. -/
theorem norm_coordinateActivity_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
      ∀ {N : ℕ}, 0 < N → ∀ (R : TaylorReplacement)
        (a b : TaylorTrimLeg N) (j : Fin N × Fin N) (i : Fin 3)
        (X : Set (AddCircle L × AddCircle L)), Bornology.IsBounded X →
        taylorTorusPoint L (samplePoint L N a.point) ∈ X →
        taylorTorusPoint L (samplePoint L N b.point) ∈ X →
        let s := ((2 : ℝ)^k)⁻¹
        let x := samplePoint L N a.point
        let d := nearestTaylorDisplacement L (a.displacement L b)
        let u := samplePoint L N j
        (s / 2)^R.moment *
          Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert (taylorTorusPoint L u) X))) *
          ‖a.liftSign L b * R.row c0 L N k b.plus x d j * R.direction b.plus d i‖ ≤
        K * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
          ((L / 2^k) / N)^2 *
          Real.exp (-(κ / 16) * Real.sqrt ((s / 2) * dist (taylorTorusPoint L x) (taylorTorusPoint L u))) := by
  obtain ⟨κmax, hκmax, h⟩ := norm_fourierProbeRow_taylorTrim_average_le c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, h⟩ := h κ hκ
  refine ⟨2 * K, by positivity, ?_⟩
  intro k L hL N hN R a b j i X hX hx hy
  let s := ((2 : ℝ)^k)⁻¹
  let x := samplePoint L N a.point
  let y := samplePoint L N b.point
  let d := nearestTaylorDisplacement L (y - x)
  let u := samplePoint L N j
  let D := Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert (taylorTorusPoint L u) X)))
  let E := Real.exp (κ * Real.sqrt (s * Metric.diam X))
  let F := Real.exp (-(κ / 16) * Real.sqrt ((s / 2) * dist (taylorTorusPoint L x) (taylorTorusPoint L u)))
  let A := ((L / (2 : ℝ)^k) / N)^2
  let U := R.row c0 L N k b.plus x d j
  let r := R.moment
  have hr : r ≤ 2 := by cases R <;> simp [r, moment]
  have hnorm := h k hL hN b.plus x y j X hX hx hy R.intervalWeight
    R.continuous_intervalWeight R.norm_intervalWeight_le r hr
  dsimp only at hnorm
  rw [← row_eq_average R c0 L N k b.plus x d j] at hnorm
  change ((s / 2) * ‖d‖)^r * D * ‖U‖ ≤ K * (1 / 2 : ℝ)^r * E * A * F at hnorm
  change (s / 2)^r * D * ‖a.liftSign L b * U * R.direction b.plus d i‖ ≤ 2 * K * E * A * F
  rw [norm_mul, norm_mul, TaylorTrimLeg.liftSign, norm_imageSign, one_mul]
  have hbase : (1 / 2 : ℝ)^r ≤ 1 := by exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ (s / 2)^r * D * (‖U‖ * (2 * ‖d‖^r)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (R.norm_direction_le b.plus d i) (norm_nonneg U))
        (by dsimp [D, s]; positivity)
    _ = 2 * (((s / 2) * ‖d‖)^r * D * ‖U‖) := by rw [mul_pow]; ring
    _ ≤ 2 * (K * (1 / 2 : ℝ)^r * E * A * F) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = (2 * (K * (1 / 2 : ℝ)^r)) * E * A * F := by ring
    _ ≤ 2 * K * E * A * F := by
      have hK' : K * (1 / 2 : ℝ)^r ≤ K := mul_le_of_le_one_right hK.le hbase
      have h2K := mul_le_mul_of_nonneg_left hK' (by norm_num : (0 : ℝ) ≤ 2)
      have hE : 0 ≤ E := Real.exp_nonneg _
      have hA : 0 ≤ A := sq_nonneg _
      have hF : 0 ≤ F := Real.exp_nonneg _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2K hE) hA) hF

end TaylorReplacement

end TiltedIsing.Impl.Reference.GMT20Parameters
