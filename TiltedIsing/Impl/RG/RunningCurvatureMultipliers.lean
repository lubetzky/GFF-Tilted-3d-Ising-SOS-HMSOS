-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureData
import Mathlib.Tactic

/-! # The source full and reference normalized multipliers

These are precisely the two quotients of Lemma 5.20 [`lem:running-curvature`], using the
cutoff and dispersion. The common multiplier is supplied in
rescaled coordinates, as explained in `RunningCurvatureMultiplierBounds`.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The full source multiplier `f/(a L + E/Z)` (Lemma 5.20 [`lem:running-curvature`]). -/
@[expose] noncomputable def runningCurvatureFullMultiplier
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z : ℝ) (q : ℝ × ℝ) : ℂ :=
  (infraredShellCutoff D j q : ℂ) /
    (a ((infraredScale D j)⁻¹ • q) * linearDispersion D flavor q +
      (localDispersion D flavor q - linearDispersion D flavor q) / (Z : ℂ))

/-- The reference source multiplier `f/(a L)` (Lemma 5.20 [`lem:running-curvature`]). -/
@[expose] noncomputable def runningCurvatureReferenceMultiplier
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (a : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  (infraredShellCutoff D j q : ℂ) /
    (a ((infraredScale D j)⁻¹ • q) * linearDispersion D flavor q)

/-- The actual comparison multiplier, with the source's common multiplier
in both denominators (Lemma 5.20 [`lem:running-curvature`]). -/
@[expose] noncomputable def runningCurvatureDifferenceMultiplier
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z : ℝ) : ℝ × ℝ → ℂ :=
  fun q => runningCurvatureFullMultiplier D j flavor a Z q -
    runningCurvatureReferenceMultiplier D j flavor a q

/-- Exact rescaling of the source comparison, including outside the shell
and at zeros of the denominators. No nonvanishing is used in this identity.
-/
theorem runningCurvatureDifferenceMultiplier_eq_rescaled
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z : ℝ) :
    runningCurvatureDifferenceMultiplier D j flavor a Z =
      (runningCurvatureSourceShell D j flavor a (infraredScale D j / Z)).difference
        (infraredScale D j) := by
  let s := infraredScale D j
  have hs : s ≠ 0 := ne_of_gt (by simp [s, infraredScale, D.dStar.property])
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  funext q
  have hcancel : s • (s⁻¹ • q) = q := by simp [smul_smul, hs]
  have hcut : rescaledInfraredShellCutoff D j (s⁻¹ • q) = infraredShellCutoff D j q := by
    change infraredShellCutoff D j (s • (s⁻¹ • q)) = _
    rw [hcancel]
  have hlin : linearDispersion D flavor (s⁻¹ • q) =
      (s : ℂ)⁻¹ * linearDispersion D flavor q := by
    simp [linearDispersion, map_smul, RCLike.real_smul_eq_coe_mul, Complex.ofReal_inv]
  have he : normalizedRescaledDispersionRemainder D j flavor (s⁻¹ • q) =
      (localDispersion D flavor q - linearDispersion D flavor q) / (s : ℂ) ^ 2 := by
    change (localDispersion D flavor (s • (s⁻¹ • q)) -
      linearDispersion D flavor (s • (s⁻¹ • q))) / (s : ℂ) ^ 2 = _
    rw [hcancel]
  change _ = (s : ℂ)⁻¹ *
    ((rescaledInfraredShellCutoff D j (s⁻¹ • q) : ℂ) /
      (a (s⁻¹ • q) * linearDispersion D flavor (s⁻¹ • q) +
        ((s / Z : ℝ) : ℂ) * normalizedRescaledDispersionRemainder D j flavor (s⁻¹ • q)) -
      (rescaledInfraredShellCutoff D j (s⁻¹ • q) : ℂ) /
        (a (s⁻¹ • q) * linearDispersion D flavor (s⁻¹ • q)))
  rw [hcut, hlin, he]
  have hden : a (s⁻¹ • q) * ((s : ℂ)⁻¹ * linearDispersion D flavor q) +
      ((s / Z : ℝ) : ℂ) * ((localDispersion D flavor q - linearDispersion D flavor q) / (s : ℂ) ^ 2) =
      (s : ℂ)⁻¹ * (a (s⁻¹ • q) * linearDispersion D flavor q +
        (localDispersion D flavor q - linearDispersion D flavor q) / (Z : ℂ)) := by
    push_cast
    field_simp
    <;> ring
  rw [hden, div_mul_eq_div_div, div_inv_eq_mul, mul_sub]
  simp only [runningCurvatureDifferenceMultiplier, runningCurvatureFullMultiplier,
    runningCurvatureReferenceMultiplier, div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp
  <;> ring

end TiltedIsing.Impl.RG
