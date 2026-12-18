-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedCutoff
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAxisRows
import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import Mathlib.Tactic

/-! # Weighted cutoff sampling along the marked displacement -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

private theorem axisStep_site_norm_le (z : ℤ) :
    ‖jetShellSite (z.sign, 0)‖ ≤ 1 ∧ ‖jetShellSite (0, z.sign)‖ ≤ 1 := by
  have h : |(z.sign : ℝ)| ≤ 1 := by
    rcases lt_trichotomy z 0 with h | rfl | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign]
    · simp [Int.sign_eq_one_of_pos h]
  constructor
  · have he : jetShellSite (z.sign, 0) = ((z.sign : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [jetShellSite]
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using h
  · have he : jetShellSite (0, z.sign) = Complex.I * ((z.sign : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [jetShellSite, Complex.mul_re, Complex.mul_im]
    simpa only [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using h

/-- A cutoff sampling step, with the spatial weight at its own starting
position, has weighted lattice cost of order (s) for unit displacement.
The starting position may have any lattice offset (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem jetAdaptedExternalCutoff_inverse_unitRow (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) (base step : ℤ × ℤ), ‖jetShellSite step‖ ≤ 1 →
        let s := infraredScale D.shell j
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let F (x : ℤ × ℤ) :=
          jetKernelOneStepLineWeight κ s (base - x) *
            ‖K (base - x + step) - K (base - x)‖
        Summable F ∧ ∑' x, F x ≤ C * s := by
  obtain ⟨A, c, hA, hc, hbound⟩ := jetAdaptedExternalCutoff_inverse_weightedDifference D
  let E := Real.exp (c * Real.sqrt (D.shell.dStar : ℝ))
  refine ⟨A * E, c / 2, by dsimp [E]; positivity, by positivity, ?_⟩
  intro κ hκ hκc j base step hstep s K F
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost : Real.exp (c * Real.sqrt (s * ‖jetShellSite step‖)) ≤ E := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.sqrt_le_sqrt
    exact (mul_le_of_le_one_right hs.le hstep).trans (infraredScale_le_dStar D.shell j)
  let U (x : ℤ × ℤ) :=
    Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x))) *
      ‖K (x + step) - K x‖
  let V (x : ℤ × ℤ) :=
    jetKernelOneStepLineWeight κ s x * ‖K (x + step) - K x‖
  obtain ⟨hU, hm⟩ := hbound j step
  have hm' : ∑' x, U x ≤ A * s * ‖jetShellSite step‖ *
      Real.exp (c * Real.sqrt (s * ‖jetShellSite step‖)) := hm
  have hpoint (x : ℤ × ℤ) : V x ≤ U x := by
    unfold V U jetKernelOneStepLineWeight
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul hκc
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs.le))
        (Real.sqrt_nonneg _) (by positivity))) (norm_nonneg _)
  have hVs := hU.of_nonneg_of_le (fun x => by unfold V jetKernelOneStepLineWeight; positivity) hpoint
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun x => base - x
      invFun := fun x => base - x
      left_inv := fun x => sub_sub_cancel _ _
      right_inv := fun x => sub_sub_cancel _ _ }
  refine ⟨e.summable_iff.mpr hVs, ?_⟩
  change ∑' x, V (e x) ≤ _
  rw [e.tsum_eq V]
  calc
    _ ≤ ∑' x, U x := hVs.tsum_le_tsum hpoint hU
    _ ≤ _ := hm'
    _ ≤ (A * s) * E :=
      mul_le_mul (mul_le_of_le_one_right (by positivity) hstep)
        hcost (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- The axis path majorant for one displaced retained leg is summable with
one dimensionless first moment. Each summand is evaluated at its own
distance from the sampled site, permitting diameter gluing at the
input weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetAdaptedExternalCutoff_inverse_axisRow (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) (anchor displacement : ℤ × ℤ),
        let s := infraredScale D.shell j
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let line (base step x : ℤ × ℤ) :=
          jetKernelOneStepLineWeight κ s (anchor + base - x) *
            ‖K (anchor + base - x + step) - K (anchor + base - x)‖
        let row (x : ℤ × ℤ) :=
          (∑ k ∈ Finset.range displacement.1.natAbs,
            line (sourceDisplacementHorizontal displacement k) (displacement.1.sign, 0) x) +
            ∑ k ∈ Finset.range displacement.2.natAbs,
              line (sourceDisplacementVertical displacement k) (0, displacement.2.sign) x
        Summable row ∧ (∑' x, row x) ≤ C * (s * ‖rgIntegerDisplacement displacement‖) := by
  obtain ⟨A, κ₀, hA, hκ₀, hbound⟩ := jetAdaptedExternalCutoff_inverse_unitRow D
  refine ⟨2 * A, κ₀, by positivity, hκ₀, ?_⟩
  intro κ hκ hκle j anchor u s K line row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hH (k : ℕ) := hbound κ hκ hκle j (anchor + sourceDisplacementHorizontal u k)
    (u.1.sign, 0) (axisStep_site_norm_le u.1).1
  have hV (k : ℕ) := hbound κ hκ hκle j (anchor + sourceDisplacementVertical u k)
    (0, u.2.sign) (axisStep_site_norm_le u.2).2
  have hHs := summable_sum (s := Finset.range u.1.natAbs) (fun k _ => (hH k).1)
  have hVs := summable_sum (s := Finset.range u.2.natAbs) (fun k _ => (hV k).1)
  refine ⟨hHs.add hVs, ?_⟩
  dsimp only [row]
  rw [hHs.tsum_add hVs, Summable.tsum_finsetSum (fun k _ => (hH k).1),
    Summable.tsum_finsetSum (fun k _ => (hV k).1)]
  calc
    _ ≤ (∑ _ ∈ Finset.range u.1.natAbs, A * s) +
        ∑ _ ∈ Finset.range u.2.natAbs, A * s :=
      add_le_add (Finset.sum_le_sum fun k _ => (hH k).2)
        (Finset.sum_le_sum fun k _ => (hV k).2)
    _ = ((u.1.natAbs + u.2.natAbs : ℕ) : ℝ) * (A * s) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
      ring
    _ ≤ (2 * ‖rgIntegerDisplacement u‖) * (A * s) :=
      mul_le_mul_of_nonneg_right (sourceDisplacementAxis_length_le u) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG
