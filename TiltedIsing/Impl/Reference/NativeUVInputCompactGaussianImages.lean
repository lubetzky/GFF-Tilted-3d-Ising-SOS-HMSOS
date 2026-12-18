-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopShellMass
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import TiltedIsing.Impl.RG.ReferencePlanarWidthImageSum
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import Mathlib.Tactic

/-! # Volume comparison for the compact-width interaction line

The Gaussian line uses periodic images. On bounded displacements the
noncentral images vanish uniformly over the allowed widths, as needed
for the finite-cutoff comparison in the proof of Lemma 5.49 [`lem:gaussian-uv-input`].
-/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem sqrt_le_one_add_sq (t : ℝ) (ht : 0 ≤ t) : Real.sqrt t ≤ 1 + t^2 := by
  by_cases h : t ≤ 1
  · exact ((Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have ht₁ : 1 ≤ t := le_of_not_ge h
    have hsq : t ≤ t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
    exact ((Real.sqrt_le_left ht).2 hsq).trans (hsq.trans (le_add_of_nonneg_left zero_le_one))

private theorem widthPotential_decay {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haw : a ≤ w) (hwb : w ≤ b) (x : ℝ × ℝ) :
    ‖referencePlanar_widthPotential w x‖ ≤
      ((a^2)⁻¹ * Real.pi⁻¹ * Real.exp 1) * Real.exp (-Real.sqrt (b⁻¹ * ‖x‖)) := by
  have hw := ha.trans_le haw
  rw [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖x‖ ^ 2 ≤ x.1^2+x.2^2 := by
    rw [Prod.norm_def, max_def]
    split_ifs <;>
      simp only [Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_left, le_add_iff_nonneg_right, sq_nonneg]
  have hpos : 0 < w^2 := by positivity
  have hsq : (b⁻¹*‖x‖)^2 ≤ (x.1^2+x.2^2)/w^2 := by
    rw [← div_eq_inv_mul, div_pow]
    calc
      _ ≤ (x.1^2+x.2^2)/b^2 := div_le_div_of_nonneg_right hnorm (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos (pow_le_pow_left₀ hw.le hwb 2)
  have he : Real.exp (-((x.1^2+x.2^2)/w^2)) ≤
      Real.exp 1 * Real.exp (-Real.sqrt (b⁻¹ * ‖x‖)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hsq, sqrt_le_one_add_sq (b⁻¹*‖x‖) (by positivity)]
  have hc : (w^2)⁻¹ * Real.pi⁻¹ ≤ (a^2)⁻¹ * Real.pi⁻¹ := by
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le haw 2)) (by positivity)
  calc
    _ ≤ ((a^2)⁻¹ * Real.pi⁻¹) *
        (Real.exp 1 * Real.exp (-Real.sqrt (b⁻¹ * ‖x‖))) :=
      mul_le_mul hc he (Real.exp_pos _).le (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- For a compact interval of positive widths the periodized Gaussian
approaches its planar value with a common rate on the central part of the
cell. In particular the bound is uniform on every fixed compact set of
relative positions as the real side length grows. -/
theorem nativeUVTorusPotential_imageError_le_on_interval {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ D > 0, ∃ c > 0, ∀ (w : ℝ) (haw : a ≤ w), w ≤ b →
      ∀ (L : ℝ) (hL : 0 < L), b ≤ L →
      ∀ x : ℝ × ℝ, ‖x‖ ≤ L/4 →
      ‖nativeUVTorusPotential L w hL (ha.trans_le haw) (referenceUV_toSquareTorus L x) -
        referencePlanar_widthPotential w x‖ ≤ D * Real.exp (-c * Real.sqrt (b⁻¹ * L)) := by
  have hb := ha.trans_le hab
  let A := (a^2)⁻¹ * Real.pi⁻¹ * Real.exp 1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C, c, hC, hc, H⟩ := referenceTorus_image_tail_bound (E := ℝ × ℝ)
    1 (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C*A, mul_pos hC hA, c, hc, ?_⟩
  intro w haw hwb L hL hLb x hx
  have hLw : w ≤ L := hwb.trans hLb
  let per (z : ℤ × ℤ) : ℝ × ℝ := (L * (z.1 : ℝ), L * (z.2 : ℝ))
  let F (z : ℤ × ℤ) := referencePlanar_widthPotential w (x + per z)
  have hscale : 1 ≤ L*b⁻¹ := (one_le_div hb).mpr hLb |>.trans_eq (div_eq_mul_inv _ _)
  have hx' : ‖x‖ ≤ (1/2 : ℝ) * L / 2 := by linarith
  obtain ⟨hs, hbound⟩ := H per L b⁻¹ A hL (inv_pos.mpr hb) hA.le hscale
    (squarePeriod_spacing L hL.le) x hx' (fun _ => 1) (referencePlanar_widthPotential w)
    (by simp) (fun y => by simpa only [neg_mul, one_mul] using widthPotential_decay ha hb haw hwb y)
  simp only [one_mul] at hs hbound
  have hzero : F 0 = referencePlanar_widthPotential w x := by simp [F, per, show ((0,0) : ℝ × ℝ) = 0 by rfl]
  rw [show nativeUVTorusPotential L w hL (ha.trans_le haw) (referenceUV_toSquareTorus L x) =
    referencePlanar_widthPeriodicLift w L x from congrFun (nativeUVTorusPotential_lift L w hL
      (ha.trans_le haw)) x, referencePlanar_widthPeriodicLift_eq_imageSum w L x (ha.trans_le haw) hLw]
  change ‖(∑' z, F z) - referencePlanar_widthPotential w x‖ ≤ _
  rw [← hzero, imageSeries_sub_zero_eq F hs]
  exact hbound

/-- The wrapped Gaussian has an integrable stretched-exponential
envelope on the full centered cell, uniform over the interval of widths. -/
theorem nativeUVTorusPotential_cellDecay_on_interval {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ D > 0, ∃ c > 0, ∀ (w : ℝ) (haw : a ≤ w), w ≤ b →
      ∀ (L : ℝ) (hL : 0 < L), b ≤ L →
      ∀ x : ℝ × ℝ, ‖x‖ ≤ L/2 →
      ‖nativeUVTorusPotential L w hL (ha.trans_le haw) (referenceUV_toSquareTorus L x)‖ ≤
        D * Real.exp (-c * Real.sqrt ‖x‖) := by
  have hb := ha.trans_le hab
  let A := (a^2)⁻¹ * Real.pi⁻¹ * Real.exp 1
  have hA : 0 < A := by unfold A; positivity
  let σ : ℝ := 1/4
  have hσ : 0 < σ := by norm_num [σ]
  obtain ⟨K, hK, hS⟩ := infrared_exp_sqrt_lattice_sum (1/2) σ (by norm_num) hσ
  obtain ⟨hs, hmass⟩ := hS σ hσ le_rfl
  let c := (1/2 : ℝ) * Real.sqrt b⁻¹
  refine ⟨A*(K/σ^2), by positivity, c, by positivity, ?_⟩
  intro w haw hwb L hL hLb x hx
  let e := Real.exp (-c * Real.sqrt ‖x‖)
  let g (z : ℤ × ℤ) := Real.exp (-(1/2 : ℝ) * Real.sqrt (σ * momentumNorm (z.1,z.2)))
  let F (z : ℤ × ℤ) := referencePlanar_widthPotential w
    (x + (L * (z.1 : ℝ), L * (z.2 : ℝ)))
  have hdom (z : ℤ × ℤ) : ‖F z‖ ≤ (A*e) * g z := by
    let u := x + (L * (z.1 : ℝ), L * (z.2 : ℝ))
    obtain ⟨hcenter,himage⟩ := topCentralImageDistances L hL x hx z
    have hα := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcenter (inv_nonneg.mpr hb.le))
    have hβ : Real.sqrt (σ * momentumNorm (z.1,z.2)) ≤ Real.sqrt (b⁻¹ * ‖u‖) := by
      apply Real.sqrt_le_sqrt
      have hscale : 1 ≤ b⁻¹ * L := (le_inv_mul_iff₀ hb).mpr (by simpa using hLb)
      calc
        _ ≤ ((b⁻¹*L)/4) * momentumNorm (z.1,z.2) :=
          mul_le_mul_of_nonneg_right (by dsimp [σ]; linarith) (momentumNorm_nonneg _)
        _ = b⁻¹ * (L/4 * momentumNorm (z.1,z.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left himage (inv_nonneg.mpr hb.le)
    change ‖referencePlanar_widthPotential w u‖ ≤ _
    rw [mul_assoc]
    refine (widthPotential_decay ha hb haw hwb u).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    dsimp only [e, g, c]
    rw [Real.sqrt_mul (inv_nonneg.mpr hb.le)] at hα
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hα,hβ]
  have hmajor : Summable (fun z => (A*e)*g z) := hs.mul_left _
  have habs := hmajor.of_nonneg_of_le (fun z => norm_nonneg (F z)) hdom
  rw [show nativeUVTorusPotential L w hL (ha.trans_le haw) (referenceUV_toSquareTorus L x) =
    referencePlanar_widthPeriodicLift w L x from congrFun (nativeUVTorusPotential_lift L w hL
      (ha.trans_le haw)) x, referencePlanar_widthPeriodicLift_eq_imageSum w L x (ha.trans_le haw)
      (hwb.trans hLb)]
  change ‖∑' z, F z‖ ≤ A*(K/σ^2)*e
  calc
    _ ≤ ∑' z, ‖F z‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' z, (A*e)*g z := habs.tsum_le_tsum hdom hmajor
    _ = (A*e) * ∑' z, g z := tsum_mul_left
    _ ≤ (A*e) * (K/σ^2) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Reference
