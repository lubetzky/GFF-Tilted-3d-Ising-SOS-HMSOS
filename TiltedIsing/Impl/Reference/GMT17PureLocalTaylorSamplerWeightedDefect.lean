-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerPlanarLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellRows
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftedResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWeightedRows
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorRows
import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
import Mathlib.Tactic

/-! # Weighted finite-size defect of the smooth Taylor sampler -/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The sampler's planar image defect pays both the square period
penalty and a stretched-exponential weight on the half-period box. -/
theorem norm_taylorSamplingProfile_sub_planar_weighted_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {L : ℝ}, 0 < L →
      ∀ x : ℝ × ℝ, |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
        ‖torusProbeKernel c0 L (taylorSamplingProfile c0) x -
          shellInverseFourierInterpolation (taylorSamplingProfile c0) x‖ *
            Real.exp (b * Real.sqrt (quotientRadius L x)) ≤ A * (32 / L^2 * (1 + 16 / L^2)) := by
  obtain ⟨C, β, hC, hβ, hdec⟩ := taylorSamplingProfile_planar_decay c0 hc
  let b := β / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let A := C * (16 : ℕ).factorial * b⁻¹ ^ 16 * Real.exp b
  refine ⟨A, b, by dsimp [A]; positivity, hb, ?_⟩
  intro L hL x hx₁ hx₂
  let m := taylorSamplingProfile c0
  let W (y : ℝ × ℝ) := Real.exp (b * Real.sqrt (quotientRadius L y))
  let G (y : ℝ × ℝ) := shellInverseFourierInterpolation m y * (W y : ℂ)
  have hG (y : ℝ × ℝ) : ‖G y‖ ≤ C * Real.exp (-b * Real.sqrt ‖y‖) := by
    have hweight := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (quotientRadius_le_norm L y)) hb.le
    dsimp only [G, W]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (C * Real.exp (-β * Real.sqrt ‖y‖)) * Real.exp (b * Real.sqrt ‖y‖) :=
        mul_le_mul (hdec y) (Real.exp_le_exp.mpr hweight)
          (Real.exp_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [b]
        ring
  have hdom (y : ℝ × ℝ) : ‖G y‖ ≤ A * (latticeWeight y.1 * latticeWeight y.2) := by
    rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (planar_moment_le_of_decay hC.le hb hG y)
    gcongr <;> norm_num
  have hsum :
      (∑' j : ℤ × ℤ, imageSign j * G (x - (L * (j.1 : ℝ), L * (j.2 : ℝ)))) =
        torusProbeKernel c0 L m x * (W x : ℂ) := by
    rw [torusProbeKernel, irModeSum_eq_image hc m ((taylorSamplingProfile_gevrey c0 hc).1)
      (fun _ hq => taylorSamplingProfile_eq_zero c0 hc hq) hL, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [G, W, quotientRadius, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul, mul_assoc]
  have h := norm_imageSeries_sub_le (G := G) (show 0 ≤ A by dsimp [A]; positivity)
    hdom hL x hx₁ hx₂
  rw [hsum, show G x = shellInverseFourierInterpolation m x * (W x : ℂ) from rfl,
    ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at h
  exact h

/-- Across the seams, the same sampler estimate holds against the
antiperiodic lift of the planar row. -/
theorem norm_taylorSamplingProfile_sub_lift_weighted_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {L : ℝ}, 1 ≤ L →
      ∀ x : ℝ × ℝ,
        let v := nearestTaylorPeriod L x
        let u := nearestTaylorDisplacement L x
        ‖torusProbeKernel c0 L (taylorSamplingProfile c0) x -
          imageSign v * shellInverseFourierInterpolation (taylorSamplingProfile c0) u‖ *
            Real.exp (b * Real.sqrt (quotientRadius L x)) ≤ A / L^2 := by
  obtain ⟨A, b, hA, hb, hbound⟩ := norm_taylorSamplingProfile_sub_planar_weighted_le c0 hc
  refine ⟨544 * A, b, by positivity, hb, ?_⟩
  intro L hL x
  dsimp only
  let m := taylorSamplingProfile c0
  let u := nearestTaylorDisplacement L x
  let v := nearestTaylorPeriod L x
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hv : x = u + (L * (v.1 : ℝ), L * (v.2 : ℝ)) := by
    dsimp only [u, v, nearestTaylorDisplacement]
    abel
  have htorus := torusProbeKernel_add_period c0 hLp.ne' m u v
  rw [← hv] at htorus
  have hradius : quotientRadius L u = quotientRadius L x := by
    simp only [u, nearestTaylorDisplacement, quotientRadius, Prod.fst_sub, Prod.snd_sub,
      circDist_sub_int_mul]
  have hu (y : ℝ) : |y - L * round (y / L)| ≤ L / 2 := by
    rw [show y - L * round (y / L) = L * (y / L - round (y / L)) by field_simp,
      abs_mul, abs_of_pos hLp]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round (y / L)) hLp.le]
  change ‖torusProbeKernel c0 L m x - imageSign v * shellInverseFourierInterpolation m u‖ * _ ≤ _
  rw [htorus, ← mul_sub, norm_mul, norm_imageSign, one_mul, ← hradius]
  refine (hbound hLp u (hu x.1) (hu x.2)).trans ?_
  have hL2 : (1 : ℝ) ≤ L^2 := one_le_pow₀ hL
  have hdiv : 16 / L^2 ≤ 16 := by
    simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) zero_lt_one hL2
  calc
    _ ≤ A * (32 / L^2 * 17) := by gcongr; linarith
    _ = _ := by ring

/-- The weighted defect of a Peano segment integral costs only the
stretched weight of the displacement of its moving center. -/
theorem norm_taylorSamplingProfile_segmentDefect_weighted_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {L : ℝ}, 1 ≤ L →
      ∀ (x d : ℝ × ℝ) (w : ℝ → ℂ) {B : ℝ}, 0 ≤ B →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t‖ ≤ B) →
      let Δ := fun y => torusProbeKernel c0 L (taylorSamplingProfile c0) y -
        imageSign (nearestTaylorPeriod L y) * shellInverseFourierInterpolation
          (taylorSamplingProfile c0) (nearestTaylorDisplacement L y)
      ‖∫ t : ℝ in 0..1, w t * Δ (x + t • d)‖ *
        Real.exp (b * Real.sqrt (quotientRadius L x)) ≤
          (B * (A / L^2)) * Real.exp (b * Real.sqrt ‖d‖) := by
  obtain ⟨A,b,hA,hb,hrow⟩ := norm_taylorSamplingProfile_sub_lift_weighted_le c0 hc
  refine ⟨A,b,hA,hb,?_⟩
  intro L hL x d w B hB hw Δ
  let P := Real.exp (b * Real.sqrt (quotientRadius L x))
  let D := Real.exp (b * Real.sqrt ‖d‖)
  have hP : 0 < P := Real.exp_pos _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => w t * Δ (x + t • d))
    (C := (B * (A / L^2) * D) / P) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
      have hweight := taylorRowWeight_le_segment L 1 b zero_le_one hb.le x 0 (-d) ht'
      simp only [one_smul, sub_zero, zero_add, smul_neg, sub_neg_eq_add, norm_neg, one_mul] at hweight
      rw [le_div_iff₀ hP, norm_mul]
      calc
        _ ≤ (B * ‖Δ (x + t • d)‖) *
            (D * Real.exp (b * Real.sqrt (quotientRadius L (x + t • d)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hw t ht') (norm_nonneg _))
            hweight hP.le (mul_nonneg hB (norm_nonneg _))
        _ = B * (‖Δ (x + t • d)‖ *
            Real.exp (b * Real.sqrt (quotientRadius L (x + t • d)))) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrow hL (x + t • d)) hB) (Real.exp_nonneg _))
  apply (le_div_iff₀ hP).mp
  simpa only [sub_zero, abs_one, mul_one] using h

/-- The weighted sampler defect is summable over the entire grid.
A second half of the exponential reserve pays the grid mass. -/
theorem sum_taylorSamplingProfile_segmentDefect_weighted_le (c0 : ℝ) (hc : 0 < c0)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {N : ℕ}, 0 < N →
      L/N ≤ H → ∀ (x d : ℝ × ℝ) (w : ℝ → ℂ) {B : ℝ}, 0 ≤ B →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t‖ ≤ B) →
      let Δ := fun y => torusProbeKernel c0 L (taylorSamplingProfile c0) y -
        imageSign (nearestTaylorPeriod L y) * shellInverseFourierInterpolation
          (taylorSamplingProfile c0) (nearestTaylorDisplacement L y)
      (∑ j : Fin N × Fin N, (L/N)^2 *
        (‖∫ t : ℝ in 0..1, w t * Δ (samplePoint L N j - x + t • d)‖ *
          Real.exp (b * Real.sqrt (quotientRadius L (samplePoint L N j - x))))) ≤
        B * (K / L^2) * Real.exp ((2*b) * Real.sqrt ‖d‖) := by
  obtain ⟨A,b,hA,hb,hδ⟩ := norm_taylorSamplingProfile_segmentDefect_weighted_le c0 hc
  obtain ⟨C,hC,hgrid⟩ := sum_taylorAnchorKernel_le (half_pos hb) hH
  refine ⟨A*C,b/2,mul_pos hA hC,half_pos hb,?_⟩
  intro L hL N hN hm x d w B hB hw Δ
  let M := B * (A/L^2) * Real.exp (b * Real.sqrt ‖d‖)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  calc
    _ ≤ ∑ j : Fin N × Fin N, M * taylorAnchorKernel (b/2) L N x j := by
      refine Finset.sum_le_sum fun j _ => ?_
      let y := samplePoint L N j - x
      let f := ‖∫ t : ℝ in 0..1, w t * Δ (y + t • d)‖
      let q := Real.sqrt (quotientRadius L y)
      have h := hδ hL y d w hB hw
      change f * Real.exp (b * q) ≤ M at h
      have he : Real.exp (b/2*q) = Real.exp (b*q) * Real.exp (-(b/2)*q) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change (L/N)^2 * (f * Real.exp (b/2*q)) ≤
        M * ((L/N)^2 * Real.exp (-(b/2)*q))
      rw [he]
      calc
        _ = (f * Real.exp (b*q)) * ((L/N)^2 * Real.exp (-(b/2)*q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ M * C := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hgrid (zero_lt_one.trans_le hL) hN hm x) hM
    _ = _ := by
      dsimp only [M]
      rw [show 2*(b/2) = b by ring]
      ring

end TiltedIsing.Impl.Reference.GMT20Parameters
