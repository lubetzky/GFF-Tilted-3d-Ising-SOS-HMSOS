-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLine
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellMarkedJets
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import Mathlib.Tactic

/-! # Folded line decay with a separate two-power defect budget -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

/-- The normalized defect has the same scale-one support as the
unmarked folded inner-shell lines. -/
theorem printedFoldedLineDefect_rescaled_support (D : InfraredShellData) (k : ℕ)
    (z : ℂ) (w : Fin 2) :
    let r := radius k
    let s := infraredScale D k
    let G := fun q => ((r : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z w q
    Function.support (shellRescaledMultiplier G s) ⊆ Metric.closedBall 0 (chartInnerLineRadius D) := by
  intro r s G q hq
  let p := -chartCellMomentum (s • q)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hsh : GMT17NativeShell.shell k p ≠ 0 := by
    intro hzero
    apply hq
    change (s : ℂ) * (((r : ℂ) ^ 2)⁻¹ * (Complex.exp ((p.1 : ℂ) * Complex.I) / 2 *
      taylorMinusSine k z (w == 0) p)) = 0
    simp only [taylorMinusSine, dressed, hzero, Complex.ofReal_zero, zero_mul, zero_div, mul_zero]
  have hnorm : momentumNorm (s • q) = Real.sqrt 2 * momentumNorm p := chartCellMomentum_norm _
  have hR : Real.sqrt 2 * ((2 * Real.pi / 3) * r) ≤ s * chartInnerLineRadius D := by
    have h := mul_le_mul_of_nonneg_right
      (le_max_right 1 (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val)) hs.le
    have he : Real.sqrt 2 * ((2 * Real.pi / 3) * r) =
        (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val) * s := by
      unfold s r infraredScale radius
      field_simp [D.dStar.property.ne']
      <;> ring
    exact he.trans_le (h.trans_eq (mul_comm _ _))
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_mul_le_mul_left _ hs
  calc
    s * ‖q‖ = ‖s • q‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    _ ≤ momentumNorm (s • q) := momentumProductNorm_le _
    _ = Real.sqrt 2 * momentumNorm p := hnorm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (shell_annulus hsh).2.le (Real.sqrt_nonneg _)).trans hR

/-- Compact rescaled support gives compact unscaled support for the
same normalized multiplier. -/
theorem printedFoldedLineDefect_normalized_hasCompactSupport
    (D : InfraredShellData) (k : ℕ) (z : ℂ) (v : Fin 2) :
    HasCompactSupport (fun q => ((radius k : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z v q) := by
  let s := infraredScale D k
  let M := chartInnerLineRadius D
  let G (v : Fin 2) (q : (ℝ × ℝ)) := ((radius k : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z v q
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  change HasCompactSupport (G v)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : (ℝ × ℝ)) (s * M)) ?_
  intro p hp
  have he : s • (s⁻¹ • p) = p := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have h := printedFoldedLineDefect_rescaled_support D k z v
    (show s⁻¹ • p ∈ Function.support (shellRescaledMultiplier (G v) s) from by
      change (s : ℂ) * G v (s • (s⁻¹ • p)) ≠ 0
      rw [he]
      exact mul_ne_zero hs' hp)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul, div_le_iff₀ hs] at h
  simpa only [Metric.mem_closedBall, dist_zero_right, mul_comm s] using h

/-- Each differentiated folded defect row is summable with the same
spatial rate as the shell, up to its common rate cap. The bound includes
the factor `radius k ^ 2` at the original cell displacement. -/
theorem printedFoldedLineDefect_weighted_rows (D : InfraredShellData) :
    ∃ cap C : ℝ, 0 < cap ∧ 0 < C ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ k : ℕ, 1 ≤ k → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w (l m : JetMultiIndex),
        let s := infraredScale D k
        let F (x : Position) := ‖jetShellMultiplierJets
          (fun v => jetShellInverseDensity 1 (printedFoldedLineDefect k z v)) l m w x‖ *
            jetKernelOneStepLineWeight κ s x
        Summable F ∧ (∑' x, F x) ≤ (radius k ^ 2 * C) * s ^ (l.order + m.order) / s := by
  obtain ⟨A, B, hA, hB, Hjets⟩ := printedFoldedLineDefect_rescaled_jets D
  let M := chartInnerLineRadius D
  obtain ⟨C, c, hC, hc, Hdec⟩ := coefficientRgShellMultiplier_spatial_of_rescaledSupport
    M D.dStar.val A B (chartInnerLineRadius_pos D) D.dStar.property hA hB
  refine ⟨c / 2, C, half_pos hc, hC, ?_⟩
  intro κ hκ hκc k hk z hz w l m s F
  let r := radius k
  let G (v : Fin 2) (q : (ℝ × ℝ)) := ((r : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z v q
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hr : 0 < r := innerDefect_radius_pos k
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hG (v : Fin 2) : ContDiff ℝ ∞ (G v) := (Hjets k hk z hz v).1
  have hsup := printedFoldedLineDefect_rescaled_support D k z w
  have hGc (v : Fin 2) : HasCompactSupport (G v) :=
    printedFoldedLineDefect_normalized_hasCompactSupport D k z v
  let d := l.val 0 + m.val 0
  let e := l.val 1 + m.val 1
  have horders : d + e = l.order + m.order := by
    simp [d, e, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  have hdeg : d + e ≤ 4 := horders ▸ Nat.add_le_add l.property m.property
  obtain ⟨hS, hNorm⟩ := Hdec s hs (infraredScale_le_dStar D k) (G w)
    (hG w) (hGc w) hsup (Hjets k hk z hz w).2 d e hdeg
  let H (x : Position) := Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) *
    ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (d, e) (x.1, x.2)‖
  have hscaled (v : Fin 2) : printedFoldedLineDefect k z v = fun q => (r : ℂ)^2 * G v q := by
    funext q
    dsimp only [G]
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ hr')]
  have hrow (x : Position) :
      jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (printedFoldedLineDefect k z v))
        l m w x = (r : ℂ)^2 * jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v)) l m w x := by
    unfold jetShellMultiplierJets
    rw [← integral_const_mul]
    congr 1
    funext q
    simp only [jetShellInverseDensity]
    rw [hscaled w]
    ring
  have hpoint (x : Position) : F x ≤ r ^ 2 * H x := by
    dsimp only [F, H]
    rw [hrow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      jetShellMultiplierJets_eq_multiPartial G 1 w (hG w) (hGc w)]
    simp only [one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    rw [mul_assoc, mul_comm (Real.exp _) _]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    apply mul_le_mul hκc (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs.le
  have hBound : Summable (fun x => r ^ 2 * H x) := hS.mul_left _
  have hF := hBound.of_nonneg_of_le (fun x =>
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hpoint
  refine ⟨hF, (hF.tsum_le_tsum hpoint hBound).trans ?_⟩
  rw [tsum_mul_left, ← horders]
  exact (mul_le_mul_of_nonneg_left hNorm (sq_nonneg _)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Printed
