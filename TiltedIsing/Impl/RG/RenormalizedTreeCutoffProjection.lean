-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeVertexClosure
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
public import TiltedIsing.Impl.RG.FirstIntegrationExternalProfileBounds
import Mathlib.Tactic

/-!
# Nested external cutoffs on the actual field carrier

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; §5.4.1 [`sec:infrared-scales`]. The infrared index is
`j = -h`: the external plateau has radius `2 s_j` and its support has
radius `4 s_j`. The plateau at j contains the support at j+1. These
multipliers are not asserted to be idempotent at a single scale.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Phase-removed external cutoff, with a plateau covering every scale-j
field. The fixed Gevrey profile is the one already used in the first step. -/
@[expose] noncomputable def renormalizedExternalCutoff (D : InfraredShellData)
    (j : ℕ) (q : ℝ × ℝ) : ℂ :=
  infraredExternalCutoffProfile ((2 * infraredScale D j)⁻¹ • q)

private theorem scale_pos (D : InfraredShellData) (j : ℕ) :
    0 < infraredScale D j := by
  exact div_pos D.dStar.property (by positivity)

/-- The external cutoff is identically one on the entire field support. -/
theorem renormalizedExternalCutoff_one (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ 2 * infraredScale D j) :
    renormalizedExternalCutoff D j q = 1 := by
  have hd : 0 < 2 * infraredScale D j := mul_pos (by norm_num) (scale_pos D j)
  have hn : ‖(2 * infraredScale D j)⁻¹ • q‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using hq)
  exact congrArg Complex.ofReal (infraredExternalCutoffProfile_one _ hn)

/-- Compact support has the uniform radius `4 s_j`, in product norm. -/
theorem renormalizedExternalCutoff_support (D : InfraredShellData) (j : ℕ) :
    Function.support (renormalizedExternalCutoff D j) ⊆
      Metric.closedBall (0 : ℝ × ℝ) (4 * infraredScale D j) := by
  intro q hq
  have hd : 0 < 2 * infraredScale D j := mul_pos (by norm_num) (scale_pos D j)
  have hs := infraredExternalCutoffProfile_support hq
  have hn : ‖(2 * infraredScale D j)⁻¹ • q‖ ≤ 2 := by
    simpa using hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)] at hn
  have hh := (inv_mul_le_iff₀ hd).mp hn
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

/-- Each symbol is genuinely smooth, rather than an indicator of a carrier. -/
theorem renormalizedExternalCutoff_contDiff (D : InfraredShellData) (j : ℕ) :
    ContDiff ℝ ∞ (renormalizedExternalCutoff D j) := by
  exact (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
    (contDiff_id.const_smul _)

/-- The Gevrey property survives the actual rescaling. -/
theorem renormalizedExternalCutoff_gevreyTwo (D : InfraredShellData) (j : ℕ) :
    IsGevreyTwo (renormalizedExternalCutoff D j) := by
  change IsGevreyTwo (fun q =>
    (infraredExternalCutoffProfile ((2 * infraredScale D j)⁻¹ • q) : ℂ))
  simpa only [Prod.mk_zero_zero, zero_add] using
    isGevreyTwo_translate_scale _
      (isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo)
      (0, 0) ((2 * infraredScale D j)⁻¹)
      (inv_pos.mpr (mul_pos (by norm_num) (scale_pos D j)))

/-- Exact nesting: an earlier external multiplier disappears when the
next infrared multiplier is applied. No constants or norms occur here. -/
theorem renormalizedExternalCutoff_nested (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) :
    renormalizedExternalCutoff D (j + 1) q * renormalizedExternalCutoff D j q =
      renormalizedExternalCutoff D (j + 1) q := by
  by_cases hz : renormalizedExternalCutoff D (j + 1) q = 0
  · simp [hz]
  · have hs := renormalizedExternalCutoff_support D (j + 1) hz
    have hb : ‖q‖ ≤ 2 * infraredScale D j := by
      simpa [infraredScale_succ, Metric.mem_closedBall, dist_zero_right,
        show ∀ s : ℝ, 4 * (s / 2) = 2 * s by intro s; ring] using hs
    rw [renormalizedExternalCutoff_one D j q hb, mul_one]

/-- Every actual cutoff-image field is fixed, including arbitrary residues. -/
theorem RenormalizedScaleField.externalCutoff_spectrum
    {D : InfraredShellData} {j : ℕ} (φ : RenormalizedScaleField D j) (q : ℝ × ℝ) :
    renormalizedExternalCutoff D j q * φ.spectrum q = φ.spectrum q := by
  by_cases hz : φ.spectrum q = 0
  · simp [hz]
  · rw [renormalizedExternalCutoff_one D j q
      ((momentumProductNorm_le q).trans (φ.support hz).le), one_mul]

/-- The multiplier on all external occurrences. Flavor phases have
already been removed, so the same even profile acts on each label. -/
@[expose] noncomputable def renormalizedExternalLegMultiplier
    (D : InfraredShellData) (j n : ℕ) (q : Fin n → ℝ × ℝ) : ℂ :=
  ∏ i, renormalizedExternalCutoff D j (q i)

/-- The Fourier representative after projecting every external leg. -/
@[expose] noncomputable def renormalizedProjectExternalSymbol
    (D : InfraredShellData) (j : ℕ) {n : ℕ}
    (K : (Fin n → ℝ × ℝ) → ℂ) (q : Fin n → ℝ × ℝ) : ℂ :=
  renormalizedExternalLegMultiplier D j n q * K q

/-- Exact identity before integration, for every kernel and every actual
field configuration. No conservation premise is imposed on the kernel. -/
theorem renormalizedProjectExternalSymbol_action (D : InfraredShellData) (j : ℕ)
    {n : ℕ} (K : (Fin n → ℝ × ℝ) → ℂ)
    (φ : Fin n → RenormalizedScaleField D j) (q : Fin n → ℝ × ℝ) :
    renormalizedProjectExternalSymbol D j K q * renormalizedScaleFieldProduct φ q =
      K q * renormalizedScaleFieldProduct φ q := by
  have hh : renormalizedExternalLegMultiplier D j n q *
      renormalizedScaleFieldProduct φ q = renormalizedScaleFieldProduct φ q := by
    simp only [renormalizedExternalLegMultiplier, renormalizedScaleFieldProduct,
      ← Finset.prod_mul_distrib, RenormalizedScaleField.externalCutoff_spectrum]
  dsimp only [renormalizedProjectExternalSymbol]
  calc
    _ = K q * (renormalizedExternalLegMultiplier D j n q *
        renormalizedScaleFieldProduct φ q) := by ring
    _ = _ := by rw [hh]

/-- The action identity holds for any Fourier integration measure and
therefore for restrictions to a momentum-conserving carrier as well. -/
theorem renormalizedProjectExternalSymbol_integral_action
    (D : InfraredShellData) (j : ℕ) {n : ℕ}
    (μ : Measure (Fin n → ℝ × ℝ)) (K : (Fin n → ℝ × ℝ) → ℂ)
    (φ : Fin n → RenormalizedScaleField D j) :
    (∫ q, renormalizedProjectExternalSymbol D j K q *
      renormalizedScaleFieldProduct φ q ∂μ) =
      ∫ q, K q * renormalizedScaleFieldProduct φ q ∂μ := by
  simp_rw [renormalizedProjectExternalSymbol_action]

/-- Applying the next cutoff removes the previous one exactly. -/
theorem renormalizedProjectExternalSymbol_nested (D : InfraredShellData) (j : ℕ)
    {n : ℕ} (K : (Fin n → ℝ × ℝ) → ℂ) :
    renormalizedProjectExternalSymbol D (j + 1)
      (renormalizedProjectExternalSymbol D j K) =
      renormalizedProjectExternalSymbol D (j + 1) K := by
  funext q
  simp only [renormalizedProjectExternalSymbol, ← mul_assoc,
    renormalizedExternalLegMultiplier, ← Finset.prod_mul_distrib,
    renormalizedExternalCutoff_nested]

/-- Exact separation of two projected quadratic legs. This is the
phase-removed on-site cross-flavor symbol, before taking absolute values. -/
theorem renormalizedExternalCutoff_cross_zero (D : InfraredShellData) (j : ℕ)
    (Δ q : ℝ × ℝ) (hsep : 8 * infraredScale D j < ‖Δ‖) :
    renormalizedExternalCutoff D j q * renormalizedExternalCutoff D j (Δ - q) = 0 := by
  by_cases hz : renormalizedExternalCutoff D j q = 0
  · simp [hz]
  by_cases hw : renormalizedExternalCutoff D j (Δ - q) = 0
  · simp [hw]
  have hq := renormalizedExternalCutoff_support D j hz
  have hw' := renormalizedExternalCutoff_support D j hw
  simp only [Metric.mem_closedBall, dist_zero_right] at hq hw'
  have ht : ‖Δ‖ ≤ ‖q‖ + ‖Δ - q‖ := by
    simpa only [add_sub_cancel] using norm_add_le q (Δ - q)
  linarith

end TiltedIsing.Impl.RG
