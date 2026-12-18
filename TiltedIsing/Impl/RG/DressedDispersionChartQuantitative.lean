-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceWitness
import Mathlib.Tactic

/-!
# Quantitative chart estimates for the canonical inverse 

The paper takes `s₀, b⋆` sufficiently small in Lemma 5.26 [`lem:dressed-dispersion-family`], whose proof
uses the chart estimates, fixes them in Lemma 5.27 [`lem:moving-first-integration`], and states that the shell,
endpoint and normalization bounds are uniform on compact liquid weight sets (§5.5.2 [`sec:finite-volume-sources`]). With the
canonical inverse chart of `physicalParameterLocalInverseData` every constant of the
chart estimates is an explicit function of three numbers:

* an upper bound `N` for `‖Dμ(p₀)⁻¹‖`, which follows from a lower bound `d` for the determinant of
 the coordinate matrix of `Dμ(p₀)` and an upper bound `G` for its entries
 (`physicalParameterInverseNorm_le_of_det`);
* a Lipschitz constant `L` of `Dμ` at `p₀`, which bounds the canonical radius from below
 (`physicalParameterInverseRadius_ge_of_lipschitz`);
* the separation `δ` of the two zeros.

This file proves the chart estimates with these explicit constants
(`dressedDispersionFamily_chartEstimateAt_of_bounds`) and assembles a `DressedSourceWitness` whose
chart, branch, point and separation constants depend only on `G, d, L, δ` and whose Gevrey
constants are given (`dressedSourceWitness_of_bounds`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff NNReal

/-! ### The canonical inverse is Lipschitz on its domain -/

/-- On the canonical ball, `μ` is anti-Lipschitz with constant `2‖Dμ(p₀)⁻¹‖`. -/
theorem physicalParameterCanonicalInverse_antilipschitz {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) {x x' : ℂ}
    (hx : x ∈ Metric.ball p₀ (physicalParameterInverseRadius D p₀))
    (hx' : x' ∈ Metric.ball p₀ (physicalParameterInverseRadius D p₀)) :
    ‖x - x'‖ ≤ 2 * physicalParameterInverseNorm D p₀ * ‖D.μ x - D.μ x'‖ := by
  obtain ⟨A, hA, -, hN⟩ := hp₀.fderiv_equiv
  have hf := physicalParameterInverse_approximatesLinearOn hp₀ hA hN x hx x' hx'
  have hc : (((2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊)⁻¹ : ℝ≥0) : ℝ) =
      (2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖)⁻¹ := by push_cast; ring
  rw [hc] at hf
  have hMpos : 0 < ‖(A.symm : ℂ →L[ℝ] ℂ)‖ := hN ▸ physicalParameterInverseNorm_pos hp₀
  set M := ‖(A.symm : ℂ →L[ℝ] ℂ)‖ with hM
  have h1 : ‖x - x'‖ ≤ M * ‖(A : ℂ →L[ℝ] ℂ) (x - x')‖ := by
    have h := (A.symm : ℂ →L[ℝ] ℂ).le_opNorm ((A : ℂ →L[ℝ] ℂ) (x - x'))
    simpa using h
  have h2 : ‖(A : ℂ →L[ℝ] ℂ) (x - x')‖ ≤
      ‖D.μ x - D.μ x'‖ + (2 * M)⁻¹ * ‖x - x'‖ := by
    have h := norm_sub_le (D.μ x - D.μ x') (D.μ x - D.μ x' - (A : ℂ →L[ℝ] ℂ) (x - x'))
    have e : D.μ x - D.μ x' - (D.μ x - D.μ x' - (A : ℂ →L[ℝ] ℂ) (x - x')) =
        (A : ℂ →L[ℝ] ℂ) (x - x') := by abel
    rw [e] at h
    linarith
  have hhalf : M * (2 * M)⁻¹ = 1 / 2 := by field_simp
  have h3 : ‖x - x'‖ ≤ M * ‖D.μ x - D.μ x'‖ + 1 / 2 * ‖x - x'‖ := by
    calc ‖x - x'‖ ≤ M * (‖D.μ x - D.μ x'‖ + (2 * M)⁻¹ * ‖x - x'‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hMpos.le)
      _ = M * ‖D.μ x - D.μ x'‖ + M * (2 * M)⁻¹ * ‖x - x'‖ := by ring
      _ = M * ‖D.μ x - D.μ x'‖ + 1 / 2 * ‖x - x'‖ := by rw [hhalf]
  rw [hN]
  linarith

/-- **The canonical inverse is Lipschitz on its domain** with constant `2‖Dμ(p₀)⁻¹‖`. -/
theorem physicalParameterLocalInverseData_lipschitz (D : BareDispersion) (p₀ : ℂ)
    (hp₀ : IsSimpleDispersionZero D p₀) {w w' : ℂ}
    (hw : w ∈ (physicalParameterLocalInverseData D p₀ hp₀).V)
    (hw' : w' ∈ (physicalParameterLocalInverseData D p₀ hp₀).V) :
    ‖(physicalParameterLocalInverseData D p₀ hp₀).π w -
        (physicalParameterLocalInverseData D p₀ hp₀).π w'‖ ≤
      2 * physicalParameterInverseNorm D p₀ * ‖w - w'‖ := by
  let I := physicalParameterLocalInverseData D p₀ hp₀
  have hU : ∀ v ∈ I.V, I.π v ∈ Metric.ball p₀ (physicalParameterInverseRadius D p₀) :=
    fun v hv => Function.invFunOn_mem hv
  have h := physicalParameterCanonicalInverse_antilipschitz hp₀ (hU w hw) (hU w' hw')
  rwa [I.rightInverse w hw, I.rightInverse w' hw'] at h

/-- The canonical inverse is continuous on its domain. -/
theorem physicalParameterLocalInverseData_continuousOn (D : BareDispersion) (p₀ : ℂ)
    (hp₀ : IsSimpleDispersionZero D p₀) :
    ContinuousOn (physicalParameterLocalInverseData D p₀ hp₀).π
      (physicalParameterLocalInverseData D p₀ hp₀).V := by
  have hN := physicalParameterInverseNorm_pos hp₀
  have hLip : LipschitzOnWith ⟨2 * physicalParameterInverseNorm D p₀, by positivity⟩
      (physicalParameterLocalInverseData D p₀ hp₀).π
      (physicalParameterLocalInverseData D p₀ hp₀).V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw w' hw'
    rw [dist_eq_norm, dist_eq_norm]
    exact physicalParameterLocalInverseData_lipschitz D p₀ hp₀ hw hw'
  exact hLip.continuousOn

/-! ### Explicit bounds for the inverse norm and the canonical radius -/

/-- The real differential at `p₀` acts by `h ↦ h.re • ℓ₁ + h.im • ℓ₂` with
`(ℓ₁, ℓ₂) = bareGradientCoordinates D p₀`. -/
theorem fderiv_apply_eq_bareGradientCoordinates (D : BareDispersion) (p : ℂ) (h : ℂ) :
    fderiv ℝ D.μ p h =
      (h.re : ℂ) * (bareGradientCoordinates D p).1 +
        (h.im : ℂ) * (bareGradientCoordinates D p).2 := by
  have hz : h = h.re • (1 : ℂ) + h.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul]
  simp [bareGradientCoordinates, Complex.real_smul]

/-- **Inverse norm from the determinant.** If the entries of the coordinate matrix of `Dμ(p₀)` are
bounded by `G` and its determinant is at least `d > 0` in absolute value, then
`‖Dμ(p₀)⁻¹‖ ≤ 4G/d` (Cramer's rule). -/
theorem physicalParameterInverseNorm_le_of_det {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) {G d : ℝ}
    (hG : ‖bareGradientCoordinates D p₀‖ ≤ G) (hd : 0 < d)
    (hdle : d ≤ |(dressedChartCoordinateMatrix (bareGradientCoordinates D p₀)).det|) :
    physicalParameterInverseNorm D p₀ ≤ 4 * G / d := by
  obtain ⟨A, hA, -, hN⟩ := hp₀.fderiv_equiv
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  rw [hN]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨h, hh⟩ : ∃ h : ℂ, (A.symm : ℂ →L[ℝ] ℂ) v = h := ⟨_, rfl⟩
  have hAh0 : fderiv ℝ D.μ p₀ h = v := by
    rw [hA, ← hh]; simp
  rw [fderiv_apply_eq_bareGradientCoordinates] at hAh0
  obtain ⟨ell, hell⟩ : ∃ e : ℂ × ℂ, bareGradientCoordinates D p₀ = e := ⟨_, rfl⟩
  rw [hell] at hG hdle hAh0
  have hre : v.re = h.re * ell.1.re + h.im * ell.2.re := by
    rw [← hAh0]; simp [Complex.mul_re]
  have him : v.im = h.re * ell.1.im + h.im * ell.2.im := by
    rw [← hAh0]; simp [Complex.mul_im]
  have hdet : (dressedChartCoordinateMatrix ell).det =
      ell.1.re * ell.2.im - ell.2.re * ell.1.im := by
    simp [dressedChartCoordinateMatrix, Matrix.det_fin_two_of]
  have hx : h.re * (dressedChartCoordinateMatrix ell).det = ell.2.im * v.re - ell.2.re * v.im := by
    rw [hdet, hre, him]; ring
  have hy : h.im * (dressedChartCoordinateMatrix ell).det = ell.1.re * v.im - ell.1.im * v.re := by
    rw [hdet, hre, him]; ring
  have h1 : ‖ell.1‖ ≤ G := (norm_fst_le ell).trans hG
  have h2 : ‖ell.2‖ ≤ G := (norm_snd_le ell).trans hG
  have b11 : |ell.1.re| ≤ G := (Complex.abs_re_le_norm _).trans h1
  have b12 : |ell.1.im| ≤ G := (Complex.abs_im_le_norm _).trans h1
  have b21 : |ell.2.re| ≤ G := (Complex.abs_re_le_norm _).trans h2
  have b22 : |ell.2.im| ≤ G := (Complex.abs_im_le_norm _).trans h2
  have vr : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have vi : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have key : ∀ t a b c e : ℝ, t * (dressedChartCoordinateMatrix ell).det = a * c - b * e →
      |a| ≤ G → |b| ≤ G → |c| ≤ ‖v‖ → |e| ≤ ‖v‖ → |t| ≤ 2 * G * ‖v‖ / d := by
    intro t a b c e ht ha hb hc he
    have habs : |t| * |(dressedChartCoordinateMatrix ell).det| ≤ 2 * G * ‖v‖ := by
      rw [← abs_mul, ht]
      calc |a * c - b * e| ≤ |a * c| + |b * e| := abs_sub _ _
        _ = |a| * |c| + |b| * |e| := by rw [abs_mul, abs_mul]
        _ ≤ G * ‖v‖ + G * ‖v‖ := by
          gcongr
        _ = 2 * G * ‖v‖ := by ring
    rw [le_div_iff₀ hd]
    calc |t| * d ≤ |t| * |(dressedChartCoordinateMatrix ell).det| :=
          mul_le_mul_of_nonneg_left hdle (abs_nonneg _)
      _ ≤ 2 * G * ‖v‖ := habs
  have hxb := key h.re ell.2.im ell.2.re v.re v.im hx b22 b21 vr vi
  have hyb := key h.im ell.1.re ell.1.im v.im v.re hy b11 b12 vi vr
  rw [hh]
  calc ‖h‖ ≤ |h.re| + |h.im| := Complex.norm_le_abs_re_add_abs_im h
    _ ≤ 2 * G * ‖v‖ / d + 2 * G * ‖v‖ / d := add_le_add hxb hyb
    _ = 4 * G / d * ‖v‖ := by ring

/-- `‖Dμ(z) − Dμ(z')‖` bounds the difference of the gradient coordinates. -/
theorem bareGradientCoordinates_sub_norm_le (D : BareDispersion) (z z' : ℂ) :
    ‖bareGradientCoordinates D z - bareGradientCoordinates D z'‖ ≤
      ‖fderiv ℝ D.μ z - fderiv ℝ D.μ z'‖ := by
  have e : bareGradientCoordinates D z - bareGradientCoordinates D z' =
      ((fderiv ℝ D.μ z - fderiv ℝ D.μ z') 1, (fderiv ℝ D.μ z - fderiv ℝ D.μ z') Complex.I) := by
    simp [bareGradientCoordinates]
  rw [e, Prod.norm_def]
  apply max_le
  · simpa using (fderiv ℝ D.μ z - fderiv ℝ D.μ z').le_opNorm 1
  · simpa using (fderiv ℝ D.μ z - fderiv ℝ D.μ z').le_opNorm Complex.I

/-- **Lower bound for the canonical radius.** If `Dμ` is `L`-Lipschitz at `p₀` and
`‖Dμ(p₀)⁻¹‖ ≤ N`, the canonical radius is at least `min 1 (1/(2NL))`. -/
theorem physicalParameterInverseRadius_ge_of_lipschitz {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) {N L : ℝ}
    (hN : physicalParameterInverseNorm D p₀ ≤ N) (hL : 0 < L)
    (hLip : ∀ z, ‖fderiv ℝ D.μ z - fderiv ℝ D.μ p₀‖ ≤ L * ‖z - p₀‖) :
    min 1 (1 / (2 * N * L)) ≤ physicalParameterInverseRadius D p₀ := by
  have hN0 := physicalParameterInverseNorm_pos hp₀
  have hNpos : 0 < N := hN0.trans_le hN
  apply le_physicalParameterInverseRadius
  refine ⟨lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro z hz
  have hz' : ‖z - p₀‖ < min 1 (1 / (2 * N * L)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  calc ‖fderiv ℝ D.μ z - fderiv ℝ D.μ p₀‖ ≤ L * ‖z - p₀‖ := hLip z
    _ ≤ L * (1 / (2 * N * L)) :=
        mul_le_mul_of_nonneg_left (hz'.le.trans (min_le_right _ _)) hL.le
    _ = 1 / (2 * N) := by field_simp
    _ ≤ 1 / (2 * physicalParameterInverseNorm D p₀) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith

/-! ### The chart estimates with explicit constants -/

private theorem sqrt_sum_ge (a b c : ℝ) (ha : 0 ≤ a) :
    a ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  calc a = Real.sqrt (a ^ 2) := by rw [Real.sqrt_sq ha]
    _ ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b, sq_nonneg c])

private theorem chartParamNorm_fst_le (y : PhysicalChartParameter) :
    ‖y.1‖ ≤ physicalChartParameterNorm y :=
  sqrt_sum_ge _ _ _ (norm_nonneg _)

private theorem chartParamNorm_snd_le (y : PhysicalChartParameter) :
    ‖y.2‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  rw [Prod.norm_def]
  apply max_le
  · have h := sqrt_sum_ge ‖y.2.1‖ ‖y.1‖ ‖y.2.2‖ (norm_nonneg _)
    rwa [show ‖y.2.1‖ ^ 2 + ‖y.1‖ ^ 2 + ‖y.2.2‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 by
      ring] at h
  · have h := sqrt_sum_ge ‖y.2.2‖ ‖y.1‖ ‖y.2.1‖ (norm_nonneg _)
    rwa [show ‖y.2.2‖ ^ 2 + ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 by
      ring] at h

/-- The explicit chart-estimate constant `C₀ = 1 + 2N + 2NL`. -/
noncomputable def dressedChartEstimateConstant (N L : ℝ) : ℝ :=
  1 + 2 * N + 2 * N * L

/-- The explicit chart-estimate threshold `η₀ = min 1 (1/(2NL)) / (2N)`. -/
noncomputable def dressedChartEstimateScale (N L : ℝ) : ℝ :=
  min 1 (1 / (2 * N * L)) / (2 * N)

theorem dressedChartEstimateConstant_pos {N L : ℝ} (hN : 0 < N) (hL : 0 < L) :
    0 < dressedChartEstimateConstant N L := by
  unfold dressedChartEstimateConstant; positivity

theorem dressedChartEstimateScale_pos {N L : ℝ} (hN : 0 < N) (hL : 0 < L) :
    0 < dressedChartEstimateScale N L := by
  unfold dressedChartEstimateScale
  exact div_pos (lt_min one_pos (by positivity)) (by positivity)

/-- **The chart estimates with explicit constants** (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]): for the
canonical inverse, an upper bound `N` for `‖Dμ(p₀)⁻¹‖` and a Lipschitz constant `L` of `Dμ` at
`p₀` give the estimates with `C₀ = dressedChartEstimateConstant N L` and
`η₀ = dressedChartEstimateScale N L`. -/
theorem dressedDispersionFamily_chartEstimateAt_of_bounds (B : DressedDispersionFamilyChartData)
    {N L : ℝ} (hN : physicalParameterInverseNorm B.D (B.p 0) ≤ N) (hL : 0 < L)
    (hLip : ∀ z, ‖fderiv ℝ B.D.μ z - fderiv ℝ B.D.μ (B.p 0)‖ ≤ L * ‖z - B.p 0‖) :
    DressedChartEstimateAt B (dressedChartEstimateConstant N L)
      (dressedChartEstimateScale N L) := by
  have hp₀ := B.simpleZero 0
  have hN0 := physicalParameterInverseNorm_pos hp₀
  have hNpos : 0 < N := hN0.trans_le hN
  have hR := physicalParameterInverseRadius_ge_of_lipschitz hp₀ hN hL hLip
  set R := min 1 (1 / (2 * N * L)) with hRdef
  have hRpos : 0 < R := lt_min one_pos (by positivity)
  set N₀ := physicalParameterInverseNorm B.D (B.p 0)
  set r := physicalParameterInverseRadius B.D (B.p 0)
  let I := physicalParameterLocalInverseData B.D (B.p 0) hp₀
  intro s₀ hs₀ bStar hs₀le hb hsmall y hy
  have hy0 : ‖y.1‖ ≤ physicalChartParameterNorm y := chartParamNorm_fst_le y
  have hy2 : ‖y.2‖ ≤ physicalChartParameterNorm y := chartParamNorm_snd_le y
  have hynn : 0 ≤ physicalChartParameterNorm y := Real.sqrt_nonneg _
  have hmul : ‖(s₀ : ℂ) * y.1‖ = s₀ * ‖y.1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀]
  have hin : ‖(s₀ : ℂ) * y.1‖ < r / (2 * N₀) := by
    rw [hmul]
    have h1 : s₀ * ‖y.1‖ ≤ bStar * s₀ ^ 2 := by
      calc s₀ * ‖y.1‖ ≤ s₀ * (bStar * s₀) :=
            mul_le_mul_of_nonneg_left (hy0.trans hy) hs₀.le
        _ = bStar * s₀ ^ 2 := by ring
    have h2 : dressedChartEstimateScale N L ≤ r / (2 * N₀) := by
      unfold dressedChartEstimateScale
      calc R / (2 * N) ≤ r / (2 * N) := div_le_div_of_nonneg_right hR (by positivity)
        _ ≤ r / (2 * N₀) := by
          apply div_le_div_of_nonneg_left (hRpos.le.trans hR) (by positivity)
          linarith
    linarith
  have hV : (s₀ : ℂ) * y.1 ∈ I.V :=
    physicalParameterLocalInverseData_ball_subset_V B.D (B.p 0) hp₀
      (by simpa [Metric.mem_ball, dist_eq_norm] using hin)
  have hpoint : ‖I.π ((s₀ : ℂ) * y.1) - B.p 0‖ ≤ 2 * N * s₀ * physicalChartParameterNorm y := by
    have h := physicalParameterLocalInverseData_lipschitz B.D (B.p 0) hp₀ hV I.zero_mem
    rw [I.π_zero, sub_zero, hmul] at h
    calc ‖I.π ((s₀ : ℂ) * y.1) - B.p 0‖ ≤ 2 * N₀ * (s₀ * ‖y.1‖) := h
      _ ≤ 2 * N * (s₀ * physicalChartParameterNorm y) := by
          gcongr
      _ = 2 * N * s₀ * physicalChartParameterNorm y := by ring
  have hCN : 2 * N ≤ dressedChartEstimateConstant N L := by
    unfold dressedChartEstimateConstant; nlinarith [mul_pos hNpos hL]
  refine ⟨hV, ?_, ?_⟩
  · change ‖I.π ((s₀ : ℂ) * y.1) - B.p 0‖ ≤ _
    calc ‖I.π ((s₀ : ℂ) * y.1) - B.p 0‖ ≤ 2 * N * s₀ * physicalChartParameterNorm y := hpoint
      _ ≤ dressedChartEstimateConstant N L * s₀ * physicalChartParameterNorm y := by
          gcongr
  · change ‖bareGradientCoordinates B.D (I.π ((s₀ : ℂ) * y.1)) - y.2 -
      bareGradientCoordinates B.D (B.p 0)‖ ≤ _
    have hgrad := (bareGradientCoordinates_sub_norm_le B.D (I.π ((s₀ : ℂ) * y.1)) (B.p 0)).trans
      (hLip _)
    calc ‖bareGradientCoordinates B.D (I.π ((s₀ : ℂ) * y.1)) - y.2 -
          bareGradientCoordinates B.D (B.p 0)‖
          = ‖(bareGradientCoordinates B.D (I.π ((s₀ : ℂ) * y.1)) -
              bareGradientCoordinates B.D (B.p 0)) - y.2‖ := by congr 1; abel
      _ ≤ ‖bareGradientCoordinates B.D (I.π ((s₀ : ℂ) * y.1)) -
              bareGradientCoordinates B.D (B.p 0)‖ + ‖y.2‖ := norm_sub_le _ _
      _ ≤ L * (2 * N * s₀ * physicalChartParameterNorm y) + physicalChartParameterNorm y := by
          gcongr
          exact hgrad.trans (mul_le_mul_of_nonneg_left hpoint hL.le)
      _ ≤ (2 * N * L + 1) * physicalChartParameterNorm y := by
          have : L * (2 * N * s₀ * physicalChartParameterNorm y) ≤
              L * (2 * N * 1 * physicalChartParameterNorm y) := by
            gcongr
          nlinarith
      _ ≤ dressedChartEstimateConstant N L * physicalChartParameterNorm y := by
          apply mul_le_mul_of_nonneg_right _ hynn
          unfold dressedChartEstimateConstant; nlinarith

/-- The explicit threshold lies inside the quantitative domain `B(0, r/(2‖Dμ(p₀)⁻¹‖))` of the
canonical inverse. -/
theorem dressedChartEstimateScale_le_domain {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) {N L : ℝ}
    (hN : physicalParameterInverseNorm D p₀ ≤ N) (hL : 0 < L)
    (hLip : ∀ z, ‖fderiv ℝ D.μ z - fderiv ℝ D.μ p₀‖ ≤ L * ‖z - p₀‖) :
    dressedChartEstimateScale N L ≤
      physicalParameterInverseRadius D p₀ / (2 * physicalParameterInverseNorm D p₀) := by
  have hN0 := physicalParameterInverseNorm_pos hp₀
  have hNpos : 0 < N := hN0.trans_le hN
  have hR := physicalParameterInverseRadius_ge_of_lipschitz hp₀ hN hL hLip
  have hRpos : 0 < min 1 (1 / (2 * N * L)) := lt_min one_pos (by positivity)
  unfold dressedChartEstimateScale
  calc min 1 (1 / (2 * N * L)) / (2 * N)
      ≤ physicalParameterInverseRadius D p₀ / (2 * N) :=
        div_le_div_of_nonneg_right hR (by positivity)
    _ ≤ physicalParameterInverseRadius D p₀ / (2 * physicalParameterInverseNorm D p₀) := by
        apply div_le_div_of_nonneg_left (hRpos.le.trans hR) (by positivity)
        linarith

/-! ### A witness with explicit constants -/

/-- The entry bound of the witness built from `G, d, L` (with `‖Dμ(p₀)⁻¹‖ ≤ 4G/d`). -/
noncomputable def dressedSourceWitnessMatrixBound (G d L : ℝ) : ℝ :=
  dressedChartMatrixBound (dressedChartEstimateConstant (4 * G / d) L) G d +
    8 * dressedChartMatrixBound (dressedChartEstimateConstant (4 * G / d) L) G d + 1

/-- The chart threshold of the witness built from `G, d, L, δ`. -/
noncomputable def dressedSourceWitnessScale (G d L δ : ℝ) : ℝ :=
  dressedChartBoundsScale (dressedChartEstimateConstant (4 * G / d) L)
    (dressedChartEstimateScale (4 * G / d) L)
    (dressedChartMatrixScale (dressedChartEstimateConstant (4 * G / d) L)
      (dressedChartEstimateScale (4 * G / d) L) G d)
    (dressedChartMatrixBound (dressedChartEstimateConstant (4 * G / d) L) G d)
    (dressedChartMatrixScale (dressedChartEstimateConstant (4 * G / d) L)
      (dressedChartEstimateScale (4 * G / d) L) G d)
    (8 * dressedChartMatrixBound (dressedChartEstimateConstant (4 * G / d) L) G d) δ

theorem dressedChartBoundsScale_pos {C₀ η₀ εM KM εS KS δ : ℝ} (hC₀ : 0 < C₀) (hη₀ : 0 < η₀)
    (hεM : 0 < εM) (hKM : 0 < KM) (hεS : 0 < εS) (hKS : 0 < KS) (hδ : 0 < δ) :
    0 < dressedChartBoundsScale C₀ η₀ εM KM εS KS δ := by
  unfold dressedChartBoundsScale
  positivity

theorem dressedSourceWitnessMatrixBound_pos {G d L : ℝ} (hG : 0 < G) (hd : 0 < d) (hL : 0 < L) :
    0 < dressedSourceWitnessMatrixBound G d L := by
  have hN : 0 < 4 * G / d := by positivity
  have hKM := dressedChartMatrixBound_pos (dressedChartEstimateConstant_pos hN hL) hG.le hd
  unfold dressedSourceWitnessMatrixBound
  positivity

theorem dressedSourceWitnessScale_pos {G d L δ : ℝ} (hG : 0 < G) (hd : 0 < d) (hL : 0 < L)
    (hδ : 0 < δ) : 0 < dressedSourceWitnessScale G d L δ := by
  have hN : 0 < 4 * G / d := by positivity
  have hC₀ := dressedChartEstimateConstant_pos hN hL
  have hη₀ := dressedChartEstimateScale_pos hN hL
  have hKM := dressedChartMatrixBound_pos hC₀ hG.le hd
  have hεM := dressedChartMatrixScale_pos hC₀ hη₀ hG.le hd
  exact dressedChartBoundsScale_pos hC₀ hη₀ hεM hKM hεM (by positivity) hδ

/-- **A witness with explicit constants** (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). Bounds `G` for the base differential, `d` for its determinant, `L` for
the Lipschitz constant of `Dμ` at `p₀`, a separation `δ` of the two zeros and Gevrey constants
`A, ρ` give a `DressedSourceWitness` whose chart, branch, point and separation constants are
explicit functions of `G, d, L, δ`, and whose Gevrey constants are `A, ρ`. -/
theorem dressedSourceWitness_of_bounds_with_fixedChartRadius (F : DressedDispersionSourceData) {G d L δ A ρ : ℝ}
    (hG : ‖bareGradientCoordinates F.chart.D (F.chart.p 0)‖ ≤ G) (hd : 0 < d)
    (hdle : d ≤ |(dressedChartCoordinateMatrix
      (bareGradientCoordinates F.chart.D (F.chart.p 0))).det|)
    (hL : 0 < L)
    (hLip : ∀ z, ‖fderiv ℝ F.chart.D.μ z - fderiv ℝ F.chart.D.μ (F.chart.p 0)‖ ≤
      L * ‖z - F.chart.p 0‖)
    (hδ : 0 < δ)
    (hsep : ∀ m n : ℤ, δ ≤ momentumNorm (Complex.equivRealProd (F.chart.p 0 - F.chart.p 1) -
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))))
    (hA : 0 < A) (hρ : 0 < ρ)
    (hGev : ∀ n q, ‖iteratedFDeriv ℝ n
      (fun k : ℝ × ℝ => F.chart.D.μ (physicalPlaneToComplex k)) q‖ ≤
        A * ρ ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∃ W : DressedSourceWitness F,
      W.chart.scaleBound = dressedSourceWitnessScale G d L δ ∧
      W.chart.matrixBound = dressedSourceWitnessMatrixBound G d L ∧
      W.branchRadius = dressedChartEstimateScale (4 * G / d) L ∧
      W.point.pointBound = dressedChartEstimateConstant (4 * G / d) L ∧
      W.point.scaleBound = dressedChartEstimateScale (4 * G / d) L ∧
      W.separation = δ ∧ W.gevreyAmplitude = A ∧ W.gevreyRadius = ρ ∧
      W.chart.fixedChartRadius = δ / 4 := by
  have hp₀ := F.chart.simpleZero 0
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hN := physicalParameterInverseNorm_le_of_det hp₀ hG hd hdle
  have hNpos : 0 < 4 * G / d := (physicalParameterInverseNorm_pos hp₀).trans_le hN
  have hEst := dressedDispersionFamily_chartEstimateAt_of_bounds F.chart hN hL hLip
  have hC₀ := dressedChartEstimateConstant_pos hNpos hL
  have hη₀ := dressedChartEstimateScale_pos hNpos hL
  have hMatrix := dressedDispersionFamily_movingMatrix_bounds_of_constants F.chart hC₀ hη₀ hEst
    hG hd hdle
  have hεM := dressedChartMatrixScale_pos hC₀ hη₀ hG0 hd
  have hKM := dressedChartMatrixBound_pos hC₀ hG0 hd
  have hSupport := dressedDispersionFamily_cutoff_support_bound_of_matrix F.chart hKM hMatrix
  obtain ⟨C, K, ρc, rInner, ε, -, hK, hρc, hε, -, hKpos, hρpos, -, hεpos, hDisjoint, hBounds⟩ :=
    dressedDispersionFamily_chartBounds_of_constants F.chart hC₀ hη₀ hEst hεM hKM hMatrix hεM
      (by positivity) hSupport hδ hsep
  let Bc : DressedSourceChartControl F :=
    { matrixBound := K
      scaleBound := ε
      fixedChartRadius := ρc
      matrixBound_pos := hKpos
      scaleBound_pos := hεpos
      fixedChartsDisjoint := hDisjoint
      chartValid := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy =>
        (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).1
      plusSupport := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq =>
        (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.2.2.2.1 q hq
      minusSupport := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq =>
        (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.2.2.2.2.1 q hq
      coordinateEntriesBound := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy i j =>
        ((hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.2.2.1 i j).1
      inverseEntriesBound := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy i j =>
        ((hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.2.2.1 i j).2
      inverseLeftIdentity := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy =>
        (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.1
      plusSupportInFixedChart := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq =>
        (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.2.2.2.2.2.1 q hq
      minusSupportInFixedChart := fun s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hq =>
        (hBounds s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy).2.2.2.2.2.2.2.2.2.2.1 q hq }
  let Pt : DressedSourcePointEstimate F :=
    { pointBound := dressedChartEstimateConstant (4 * G / d) L
      scaleBound := dressedChartEstimateScale (4 * G / d) L
      pointBound_pos := hC₀
      scaleBound_pos := hη₀
      point_spec := fun s₀ hs₀ hs₀le bStar hb hsmall y hy =>
        (hEst s₀ hs₀ bStar hs₀le hb hsmall y hy).2.1 }
  have hdom := dressedChartEstimateScale_le_domain hp₀ hN hL hLip
  have hbranch : ContinuousOn
      (physicalParameterLocalInverseData F.chart.D (F.chart.p 0) hp₀).π
      (Metric.ball (0 : ℂ) (dressedChartEstimateScale (4 * G / d) L)) :=
    (physicalParameterLocalInverseData_continuousOn F.chart.D (F.chart.p 0) hp₀).mono
      ((Metric.ball_subset_ball hdom).trans
        (physicalParameterLocalInverseData_ball_subset_V F.chart.D (F.chart.p 0) hp₀))
  refine ⟨{ chart := Bc
            branchRadius := dressedChartEstimateScale (4 * G / d) L
            branchRadius_pos := hη₀
            branch_continuousOn := hbranch
            point := Pt
            separation := δ
            separation_pos := hδ
            separation_le := hsep
            gevreyAmplitude := A
            gevreyRadius := ρ
            gevreyAmplitude_pos := hA
            gevreyRadius_pos := hρ
            gevrey_bound := hGev }, hε, hK, rfl, rfl, rfl, rfl, rfl, rfl, hρc⟩

/-- A quantitative witness from bounds on the bare differential, its
variation, root separation, and the bare Gevrey constants. -/
theorem dressedSourceWitness_of_bounds (F : DressedDispersionSourceData) {G d L δ A ρ : ℝ}
    (hG : ‖bareGradientCoordinates F.chart.D (F.chart.p 0)‖ ≤ G) (hd : 0 < d)
    (hdle : d ≤ |(dressedChartCoordinateMatrix
      (bareGradientCoordinates F.chart.D (F.chart.p 0))).det|)
    (hL : 0 < L)
    (hLip : ∀ z, ‖fderiv ℝ F.chart.D.μ z - fderiv ℝ F.chart.D.μ (F.chart.p 0)‖ ≤
      L * ‖z - F.chart.p 0‖)
    (hδ : 0 < δ)
    (hsep : ∀ m n : ℤ, δ ≤ momentumNorm (Complex.equivRealProd (F.chart.p 0 - F.chart.p 1) -
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))))
    (hA : 0 < A) (hρ : 0 < ρ)
    (hGev : ∀ n q, ‖iteratedFDeriv ℝ n
      (fun k : ℝ × ℝ => F.chart.D.μ (physicalPlaneToComplex k)) q‖ ≤
        A * ρ ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∃ W : DressedSourceWitness F,
      W.chart.scaleBound = dressedSourceWitnessScale G d L δ ∧
      W.chart.matrixBound = dressedSourceWitnessMatrixBound G d L ∧
      W.branchRadius = dressedChartEstimateScale (4 * G / d) L ∧
      W.point.pointBound = dressedChartEstimateConstant (4 * G / d) L ∧
      W.point.scaleBound = dressedChartEstimateScale (4 * G / d) L ∧
      W.separation = δ ∧ W.gevreyAmplitude = A ∧ W.gevreyRadius = ρ := by
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _⟩ :=
    dressedSourceWitness_of_bounds_with_fixedChartRadius F hG hd hdle hL hLip hδ hsep hA hρ hGev
  exact ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end TiltedIsing.Impl.RG

/-!
## `dressedDispersionFamily_chartEstimateAt_of_bounds` (PROVEN)

* Source: `lem:dressed-dispersion-family`, proof, the proof of Lemma 5.26 [`lem:dressed-dispersion-family`] (the chart estimates
 `|p(y) − p⁰| ≤ C s₀ |y|`, `|ℓ(y) − ℓ⁰| ≤ C |y|` for `b⋆ s₀²` small), with the canonical inverse
 `π` of §5.4.3 [`sec:physical-matching`].
* Lean: for `B: DressedDispersionFamilyChartData`, `N ≥ ‖Dμ(p₀)⁻¹‖`, `L > 0` with
 `‖Dμ(z) − Dμ(p₀)‖ ≤ L‖z − p₀‖` for all `z`: `DressedChartEstimateAt B C₀ η₀` with
 `C₀ = 1 + 2N + 2NL`, `η₀ = min 1 (1/(2NL)) / (2N)`.
* Quantifiers: constants before `s₀, b⋆, y`, as in the source. Premises: `N` and `L` are bounds,
 discharged for the Kasteleyn data by `physicalParameterInverseNorm_le_of_det` (`N = 4G/d`) and
 `kasteleynBareDifferential_sub_norm_le` (`L = 2`).

## `dressedSourceWitness_of_bounds` (PROVEN)

* Source: the constants that `lem:dressed-dispersion-family` (Lemma 5.26 [`lem:dressed-dispersion-family`]) requires "sufficiently
 small" against, with the bare hypotheses §5.4.1 [`sec:infrared-scales`] (Gevrey), the proof of Lemma 5.26 [`lem:dressed-dispersion-family`] (two separated simple
 zeros).
* Lean: from `‖ℓ⁰‖ ≤ G`, `0 < d ≤ |det A₀|`, the Lipschitz bound `L`, a separation `δ`, and Gevrey
 constants `A, ρ`: a `DressedSourceWitness F` with chart threshold `dressedSourceWitnessScale G d L δ`,
 entry bound `dressedSourceWitnessMatrixBound G d L`, branch radius and point threshold
 `dressedChartEstimateScale (4G/d) L`, point constant `dressedChartEstimateConstant (4G/d) L`,
 separation `δ`, Gevrey constants `A, ρ`.
* No source premise is added: all inputs are bounds on the bare data.
-/

