-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScaleParameters
import Mathlib.Tactic

/-! # Scale normalization for the common Gram and edge bounds -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A single fermion fugacity reserve works at every shell scale for
the enlarged Gram majorant after dividing out the placement reserve. -/
theorem referencePlanar_p115_scaleReserves_of_small (G ε : ℝ) (hG : 0 ≤ G) (hε : 0 < ε) (h : ℤ)
    (hsmall : Real.sqrt (G/(4/5)) * ε ≤ 1/64) :
    let A := referenceUV_fermionFugacity ε h
    let g := Real.sqrt ((G * (2 : ℝ)^h)/(4/5))
    0 < A ∧ A/Real.sqrt 2 + 4*g ≤ A ∧ (A/Real.sqrt 2)/A + g/A ≤ 4/5 ∧
      ENNReal.ofReal (25*(g/A)^2) ≤ 1/32 := by
  intro A g
  have hA : 0 < A := by unfold A referenceUV_fermionFugacity; positivity
  have hg₀ : 0 ≤ g := Real.sqrt_nonneg _
  have hs : 0 < Real.sqrt ((2 : ℝ)^h) := by positivity
  have hratio : g/A = Real.sqrt (G/(4/5)) * ε := by
    unfold g A referenceUV_fermionFugacity
    rw [show G * (2 : ℝ)^h / (4/5) = (G/(4/5)) * (2 : ℝ)^h by ring,
      Real.sqrt_mul (by positivity : 0 ≤ G/(4/5))]
    field_simp
  have hrt : (A/Real.sqrt 2)/A = (Real.sqrt 2)⁻¹ := by
    field_simp
  have hrt₁ : (Real.sqrt 2)⁻¹ ≤ (3/4 : ℝ) := by
    have ht : 0 < Real.sqrt 2 := by positivity
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h : (4/3 : ℝ) ≤ Real.sqrt 2 := by
      by_contra! h
      nlinarith only [ht, hs, mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt 2 + 4/3 by positivity)]
    exact (inv_le_comm₀ ht (by norm_num)).mpr (by norm_num; exact h)
  have hg : 0 ≤ g/A := div_nonneg hg₀ hA.le
  have hr : g/A ≤ 1/64 := by rw [hratio]; exact hsmall
  refine ⟨hA, ?_, ?_, ?_⟩
  · have h : (A/Real.sqrt 2 + 4*g)/A ≤ 1 := by
      rw [add_div, mul_div_assoc, hrt]
      linarith only [hrt₁, hr]
    simpa only [one_mul] using (div_le_iff₀ hA).mp h
  · rw [hrt]
    linarith only [hrt₁, hr]
  · have H : 25*(g/A)^2 ≤ (1/32 : ℝ) := by
      have hx := pow_le_pow_left₀ hg hr 2
      linarith only [hx]
    have h := ENNReal.ofReal_le_ofReal H
    norm_num [ENNReal.ofReal_div_of_pos] at h ⊢
    exact h

/-- The edge-to-Gram ratio carries exactly the normalization of
the joint shell norm. Its constant depends on the common edge and
Gram majorants chosen for the histories. -/
theorem referencePlanar_p115_branchingParameter_eq_scaled (G J : ℝ)
    (hG : 0 < G) (hJ : 0 ≤ J) (h : ℤ) :
    ENNReal.ofReal ((J * (2 : ℝ)^(-h)) / ((G * (2 : ℝ)^h)/(4/5))) =
      ENNReal.ofReal (J/(G/(4/5))) * referenceUV_uvNormScale h := by
  unfold referenceUV_uvNormScale
  rw [← ENNReal.ofReal_mul (by positivity), show -2*h = -h + -h by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]
  congr 1
  have hs : (2 : ℝ)^h ≠ 0 := by positivity
  field_simp
  <;> ring

end TiltedIsing.Impl.RG
