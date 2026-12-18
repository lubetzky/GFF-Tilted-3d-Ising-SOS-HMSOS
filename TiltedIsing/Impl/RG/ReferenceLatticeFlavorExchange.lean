-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeAdaptedData
public import TiltedIsing.Impl.RG.ReferenceLatticeProfile
import Mathlib.Tactic

/-!
# The flavor exchange of the adapted infrared data

The source obtains `Δ = det A > 0` by the instruction "label the zeros so that `Δ = det A > 0`" (§5.4.1 [`sec:infrared-scales`]). `AdaptedInfraredCutoffData` fixes flavor `0`
by `L₀(q) = (Aq)₁ + i(Aq)₂` and has no sign condition on `det A`. This file builds the
flavor-exchanged datum explicitly and the oriented datum.

## Mathematical content

Exchanging the flavor labels replaces the zeros `p^ω` and the differentials by their relabelled
versions; the dispersion `D`, the scale `d_*` and the profile `χ` are unchanged. Since
`L₁ = -conj L₀` (§5.4.1 [`sec:infrared-scales`]), the new flavor-`0` linear dispersion is
`L₁(q) = -(Aq)₁ + i(Aq)₂ = (RAq)₁ + i(RAq)₂` with the reflection `R(x, y) = (-x, y)`; hence the new
adapted map is `A' = RA`, with `det A' = -det A` and `|A'q| = |Aq|`. All margins of the datum are
preserved: the chart radii and the separation of the zero classes are symmetric in the two
flavors, and `‖A'^{-1}‖ ≤ ‖A^{-1}‖` because `R` is an isometry of the product norm. So the
exchanged datum is again an `AdaptedInfraredCutoffData` (`referenceLatticeFlavorExchange`), and
exactly one of `D`, its exchange has `det A > 0` (`referenceLatticeOriented`,
`referenceLatticeOriented_det_pos`).

Under the exchange the profile, the scales, the shells and the adapted cutoffs `χ(Aq/s_j)` are
invariant (`χ` is radial and `|RAq| = |Aq|`); the linear and local dispersions, and every
multiplier built from them, are relabelled by the transposition of the two flavors; GMT20's
chiral symbols built from `A'` are those built from `A` with the two chiralities exchanged.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### The transposition of the flavor labels -/

/-- The transposition `0 ↔ 1` of the two flavor labels. -/
def referenceLatticeFlavorSwap (flavor : Fin 2) : Fin 2 :=
  Equiv.swap (0 : Fin 2) 1 flavor

@[simp] theorem referenceLatticeFlavorSwap_zero : referenceLatticeFlavorSwap 0 = 1 :=
  Equiv.swap_apply_left _ _

@[simp] theorem referenceLatticeFlavorSwap_one : referenceLatticeFlavorSwap 1 = 0 :=
  Equiv.swap_apply_right _ _

@[simp] theorem referenceLatticeFlavorSwap_swap (flavor : Fin 2) :
    referenceLatticeFlavorSwap (referenceLatticeFlavorSwap flavor) = flavor :=
  Equiv.swap_apply_self _ _ _

/-- The torus distance between momenta is symmetric. -/
theorem momentumTorusDistance_comm (q p : ℝ × ℝ) :
    momentumTorusDistance q p = momentumTorusDistance p q := by
  unfold momentumTorusDistance
  congr 1
  ext r
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    simp only [momentumNorm, Int.cast_neg]
    congr 1
    ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    simp only [momentumNorm, Int.cast_neg]
    congr 1
    ring

/-! ### Exchanged shell data -/

/-- The shell dispersion datum with the two flavor labels exchanged. -/
def referenceLatticeShellDispersionFlavorExchange (S : ShellDispersionData) :
    ShellDispersionData where
  D := S.D
  p flavor := S.p (referenceLatticeFlavorSwap flavor)
  differential flavor := S.differential (referenceLatticeFlavorSwap flavor)
  D_periodic := S.D_periodic
  D_gevreyTwo := S.D_gevreyTwo
  p_ne := by
    rw [referenceLatticeFlavorSwap_zero, referenceLatticeFlavorSwap_one]
    exact S.p_ne.symm
  zero flavor := S.zero _
  hasDifferential flavor := S.hasDifferential _
  differential_bijective flavor := S.differential_bijective _

/-- The canonical local chart radius is relabelled by the exchange. -/
theorem shellLocalRadius_referenceLatticeFlavorExchange (S : ShellDispersionData)
    (flavor : Fin 2) :
    shellLocalRadius (referenceLatticeShellDispersionFlavorExchange S) flavor =
      shellLocalRadius S (referenceLatticeFlavorSwap flavor) := rfl

/-- The infrared shell datum with the two flavor labels exchanged: same dispersion, scale and
profile. -/
def referenceLatticeInfraredShellFlavorExchange (D : InfraredShellData) : InfraredShellData where
  toShellDispersionData := referenceLatticeShellDispersionFlavorExchange D.toShellDispersionData
  dStar := D.dStar
  chi := D.chi
  chart_radius := D.chart_radius
  dStar_small flavor := by
    rw [shellLocalRadius_referenceLatticeFlavorExchange]
    exact D.dStar_small _
  zero_separation := by
    change 8 * D.dStar.1 <
      momentumTorusDistance (D.p (referenceLatticeFlavorSwap 0))
        (D.p (referenceLatticeFlavorSwap 1))
    rw [referenceLatticeFlavorSwap_zero, referenceLatticeFlavorSwap_one, momentumTorusDistance_comm]
    exact D.zero_separation
  chi_gevreyTwo := D.chi_gevreyTwo
  chi_even := D.chi_even
  chi_radial := D.chi_radial
  chi_antitone := D.chi_antitone
  chi_one := D.chi_one
  chi_zero := D.chi_zero

theorem linearDispersion_referenceLatticeFlavorExchange (D : InfraredShellData) (flavor : Fin 2)
    (q : ℝ × ℝ) :
    linearDispersion (referenceLatticeInfraredShellFlavorExchange D) flavor q =
      linearDispersion D (referenceLatticeFlavorSwap flavor) q := rfl

theorem localDispersion_referenceLatticeFlavorExchange (D : InfraredShellData) (flavor : Fin 2)
    (q : ℝ × ℝ) :
    localDispersion (referenceLatticeInfraredShellFlavorExchange D) flavor q =
      localDispersion D (referenceLatticeFlavorSwap flavor) q := rfl

theorem infraredScale_referenceLatticeFlavorExchange (D : InfraredShellData) (j : ℕ) :
    infraredScale (referenceLatticeInfraredShellFlavorExchange D) j = infraredScale D j := rfl

theorem infraredShellCutoff_referenceLatticeFlavorExchange (D : InfraredShellData) (j : ℕ) :
    infraredShellCutoff (referenceLatticeInfraredShellFlavorExchange D) j =
      infraredShellCutoff D j := rfl

/-- The exchange does not change the admissible profile. -/
theorem referenceLatticeProfile_referenceLatticeFlavorExchange (D : InfraredShellData) :
    (referenceLatticeInfraredShellFlavorExchange D).referenceLatticeProfile =
      D.referenceLatticeProfile := rfl

/-! ### The reflection `R(x, y) = (-x, y)` -/

/-- The reflection `R(x, y) = (-x, y)` of `ℝ²`. -/
noncomputable def referenceLatticeReflection : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem referenceLatticeReflection_apply (v : ℝ × ℝ) :
    referenceLatticeReflection v = (-v.1, v.2) := by
  simp [referenceLatticeReflection]

theorem referenceLatticeReflection_symm_apply (v : ℝ × ℝ) :
    referenceLatticeReflection.symm v = (-v.1, v.2) := by
  simp [referenceLatticeReflection]

theorem momentumNorm_referenceLatticeReflection (v : ℝ × ℝ) :
    momentumNorm (referenceLatticeReflection v) = momentumNorm v := by
  rw [referenceLatticeReflection_apply]
  simp [momentumNorm]

theorem norm_referenceLatticeReflection_symm (v : ℝ × ℝ) :
    ‖referenceLatticeReflection.symm v‖ = ‖v‖ := by
  rw [referenceLatticeReflection_symm_apply, Prod.norm_def, Prod.norm_def, norm_neg]

/-- Composing with the reflection does not increase the norm of the inverse. -/
theorem referenceLatticeReflection_trans_symm_norm_le (A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    ‖(A.trans referenceLatticeReflection).symm.toContinuousLinearMap‖ ≤
      ‖A.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hv : (A.trans referenceLatticeReflection).symm.toContinuousLinearMap v =
      A.symm.toContinuousLinearMap (referenceLatticeReflection.symm v) := rfl
  rw [hv]
  calc ‖A.symm.toContinuousLinearMap (referenceLatticeReflection.symm v)‖ ≤
        ‖A.symm.toContinuousLinearMap‖ * ‖referenceLatticeReflection.symm v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖A.symm.toContinuousLinearMap‖ * ‖v‖ := by rw [norm_referenceLatticeReflection_symm]

/-! ### The exchanged adapted datum -/

private theorem referenceLatticeFlavorExchange_radius_min (D : InfraredShellData) :
    min (shellLocalRadius (referenceLatticeInfraredShellFlavorExchange D).toShellDispersionData 0)
        (shellLocalRadius (referenceLatticeInfraredShellFlavorExchange D).toShellDispersionData 1) =
      min (shellLocalRadius D.toShellDispersionData 0)
        (shellLocalRadius D.toShellDispersionData 1) := by
  change min (shellLocalRadius D.toShellDispersionData (referenceLatticeFlavorSwap 0))
      (shellLocalRadius D.toShellDispersionData (referenceLatticeFlavorSwap 1)) = _
  rw [referenceLatticeFlavorSwap_zero, referenceLatticeFlavorSwap_one, min_comm]

private theorem referenceLatticeFlavorExchange_distance (D : InfraredShellData) :
    momentumTorusDistance ((referenceLatticeInfraredShellFlavorExchange D).p 0)
        ((referenceLatticeInfraredShellFlavorExchange D).p 1) =
      momentumTorusDistance (D.p 0) (D.p 1) := by
  change momentumTorusDistance (D.p (referenceLatticeFlavorSwap 0))
      (D.p (referenceLatticeFlavorSwap 1)) = _
  rw [referenceLatticeFlavorSwap_zero, referenceLatticeFlavorSwap_one, momentumTorusDistance_comm]

/-- **The flavor-exchanged datum (§5.4.1 [`sec:infrared-scales`]).** The two flavor labels are exchanged; the adapted
map becomes `A' = RA`, `R(x, y) = (-x, y)`. It is again an admissible
`AdaptedInfraredCutoffData`: every field is proved, none is assumed. -/
noncomputable def referenceLatticeFlavorExchange (D : AdaptedInfraredCutoffData) :
    AdaptedInfraredCutoffData where
  shell := referenceLatticeInfraredShellFlavorExchange D.shell
  dispersion_reflection := D.dispersion_reflection
  opposite_zeros := by
    change D.shell.p (referenceLatticeFlavorSwap 1) = -D.shell.p (referenceLatticeFlavorSwap 0)
    rw [referenceLatticeFlavorSwap_one, referenceLatticeFlavorSwap_zero, D.opposite_zeros,
      neg_neg]
  linear_minus_reflection q := by
    rw [linearDispersion_referenceLatticeFlavorExchange,
      linearDispersion_referenceLatticeFlavorExchange, referenceLatticeFlavorSwap_one,
      referenceLatticeFlavorSwap_zero, D.linear_minus_reflection q, star_neg, star_star, neg_neg]
  A := D.A.trans referenceLatticeReflection
  adapted_chart_margin := by
    rw [referenceLatticeFlavorExchange_radius_min]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (referenceLatticeReflection_trans_symm_norm_le D.A)
        (by have := D.shell.dStar.2; positivity : (0 : ℝ) ≤ 2 * D.shell.dStar.1))
      D.adapted_chart_margin
  adapted_separation_margin := by
    rw [referenceLatticeFlavorExchange_distance]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (referenceLatticeReflection_trans_symm_norm_le D.A)
        (by have := D.shell.dStar.2; positivity : (0 : ℝ) ≤ 2 * D.shell.dStar.1))
      D.adapted_separation_margin
  linear_plus_coordinates q := by
    rw [linearDispersion_referenceLatticeFlavorExchange, referenceLatticeFlavorSwap_zero,
      D.linear_minus_reflection, D.linear_plus_coordinates]
    change _ = (((referenceLatticeReflection (D.A q)).1 : ℝ) : ℂ) +
      Complex.I * (((referenceLatticeReflection (D.A q)).2 : ℝ) : ℂ)
    rw [referenceLatticeReflection_apply]
    apply Complex.ext <;> simp
  linear_plus_norm q := by
    rw [linearDispersion_referenceLatticeFlavorExchange, referenceLatticeFlavorSwap_zero,
      D.linear_minus_reflection, norm_neg, norm_star, D.linear_plus_norm]
    change _ = momentumNorm (referenceLatticeReflection (D.A q))
    rw [momentumNorm_referenceLatticeReflection]

theorem referenceLatticeFlavorExchange_shell (D : AdaptedInfraredCutoffData) :
    (referenceLatticeFlavorExchange D).shell =
      referenceLatticeInfraredShellFlavorExchange D.shell :=
  rfl

theorem referenceLatticeFlavorExchange_A_apply (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    (referenceLatticeFlavorExchange D).A q = referenceLatticeReflection (D.A q) := rfl

/-- `|A'q| = |Aq|`. -/
theorem momentumNorm_referenceLatticeFlavorExchange_A (D : AdaptedInfraredCutoffData)
    (q : ℝ × ℝ) :
    momentumNorm ((referenceLatticeFlavorExchange D).A q) = momentumNorm (D.A q) :=
  momentumNorm_referenceLatticeReflection _

/-- `det A' = -det A`. -/
theorem referenceLatticeAdaptedMatrix_flavorExchange_det (D : AdaptedInfraredCutoffData) :
    (referenceLatticeAdaptedMatrix (referenceLatticeFlavorExchange D)).det =
      -(referenceLatticeAdaptedMatrix D).det := by
  simp only [referenceLatticeAdaptedMatrix, Matrix.det_fin_two_of,
    referenceLatticeFlavorExchange_A_apply, referenceLatticeReflection_apply]
  ring

/-- GMT20's chiral symbols built from `A'` are those built from `A` with the chiralities
exchanged. -/
theorem referenceLatticeGMT20Dispersion_flavorExchange (D : AdaptedInfraredCutoffData)
    (ω : Bool) (q : ℝ × ℝ) :
    referenceLatticeGMT20Dispersion
        (referenceLatticeAdaptedMatrix (referenceLatticeFlavorExchange D)) ω q =
      referenceLatticeGMT20Dispersion (referenceLatticeAdaptedMatrix D) (!ω) q := by
  cases ω
  · rw [← linearDispersion_one_eq_referenceLatticeGMT20Dispersion,
      referenceLatticeFlavorExchange_shell, linearDispersion_referenceLatticeFlavorExchange,
      referenceLatticeFlavorSwap_one, linearDispersion_zero_eq_referenceLatticeGMT20Dispersion]
    rfl
  · rw [← linearDispersion_zero_eq_referenceLatticeGMT20Dispersion,
      referenceLatticeFlavorExchange_shell, linearDispersion_referenceLatticeFlavorExchange,
      referenceLatticeFlavorSwap_zero, linearDispersion_one_eq_referenceLatticeGMT20Dispersion]
    rfl

/-! ### Invariance of the cutoff-level objects under the exchange -/

/-- The adapted cutoff `χ(Aq/s_j)` is invariant under the exchange. -/
theorem adaptedInfraredCutoff_referenceLatticeFlavorExchange (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredCutoff (referenceLatticeFlavorExchange D) j q = adaptedInfraredCutoff D j q := by
  unfold adaptedInfraredCutoff
  change D.shell.chi (referenceLatticeReflection (D.A ((infraredScale D.shell j)⁻¹ • q))) =
    D.shell.chi (D.A ((infraredScale D.shell j)⁻¹ • q))
  exact D.shell.chi_radial _ _ (momentumNorm_referenceLatticeReflection _)

theorem adaptedInfraredShellCutoff_referenceLatticeFlavorExchange
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredShellCutoff (referenceLatticeFlavorExchange D) j q =
      adaptedInfraredShellCutoff D j q := by
  unfold adaptedInfraredShellCutoff
  rw [adaptedInfraredCutoff_referenceLatticeFlavorExchange,
    adaptedInfraredCutoff_referenceLatticeFlavorExchange]

theorem adaptedOuterCutoffNumerator_referenceLatticeFlavorExchange
    (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    adaptedOuterCutoffNumerator (referenceLatticeFlavorExchange D) q =
      adaptedOuterCutoffNumerator D q := by
  unfold adaptedOuterCutoffNumerator
  change D.shell.chi (referenceLatticeReflection (D.A (D.shell.dStar.1⁻¹ • q))) -
      D.shell.chi (D.shell.dStar.1⁻¹ • q) = _
  rw [D.shell.chi_radial _ _ (momentumNorm_referenceLatticeReflection _)]

theorem adaptedRescaledShellCutoff_referenceLatticeFlavorExchange
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    adaptedRescaledShellCutoff (referenceLatticeFlavorExchange D) j q =
      adaptedRescaledShellCutoff D j q := by
  unfold adaptedRescaledShellCutoff
  change D.shell.chi (referenceLatticeReflection (D.A q)) -
      D.shell.chi (referenceLatticeReflection (D.A ((2 : ℝ) • q))) = _
  rw [D.shell.chi_radial _ _ (momentumNorm_referenceLatticeReflection _),
    D.shell.chi_radial (referenceLatticeReflection (D.A ((2 : ℝ) • q))) _
      (momentumNorm_referenceLatticeReflection _)]

/-- The adapted shell multiplier `f^A_{j,ω}/D_ω` is relabelled by the exchange. -/
theorem adaptedInfraredShellMultiplier_referenceLatticeFlavorExchange
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) :
    adaptedInfraredShellMultiplier (referenceLatticeFlavorExchange D) j flavor q =
      adaptedInfraredShellMultiplier D j (referenceLatticeFlavorSwap flavor) q := by
  unfold adaptedInfraredShellMultiplier
  rw [adaptedInfraredShellCutoff_referenceLatticeFlavorExchange]
  rfl

/-- The outer-cutoff covariance symbol is relabelled by the exchange. -/
theorem adaptedOuterCutoffDifference_referenceLatticeFlavorExchange
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (q : ℝ × ℝ) :
    adaptedOuterCutoffDifference (referenceLatticeFlavorExchange D) flavor q =
      adaptedOuterCutoffDifference D (referenceLatticeFlavorSwap flavor) q := by
  unfold adaptedOuterCutoffDifference
  rw [adaptedOuterCutoffNumerator_referenceLatticeFlavorExchange]
  rfl

theorem adaptedOuterCutoffCovariance_referenceLatticeFlavorExchange
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) (x : ℝ × ℝ) :
    adaptedOuterCutoffCovariance (referenceLatticeFlavorExchange D) flavor x =
      adaptedOuterCutoffCovariance D (referenceLatticeFlavorSwap flavor) x := by
  unfold adaptedOuterCutoffCovariance
  congr 1
  funext q
  exact adaptedOuterCutoffDifference_referenceLatticeFlavorExchange D flavor q

/-! ### The oriented datum -/

/-- The oriented datum: `D` itself if `det A > 0`, its flavor exchange otherwise (§5.4.1 [`sec:infrared-scales`],
"label the zeros so that `Δ = det A > 0`"). -/
noncomputable def referenceLatticeOriented (D : AdaptedInfraredCutoffData) :
    AdaptedInfraredCutoffData :=
  if 0 < (referenceLatticeAdaptedMatrix D).det then D else referenceLatticeFlavorExchange D

/-- The relabelling of the flavors performed by the orientation: the identity if `det A > 0`,
the transposition otherwise. -/
noncomputable def referenceLatticeOrientedFlavor (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) : Fin 2 :=
  if 0 < (referenceLatticeAdaptedMatrix D).det then flavor else referenceLatticeFlavorSwap flavor

theorem referenceLatticeOrientedFlavor_involutive (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) :
    referenceLatticeOrientedFlavor D (referenceLatticeOrientedFlavor D flavor) = flavor := by
  unfold referenceLatticeOrientedFlavor
  split_ifs <;> simp

/-- The adapted matrix of the oriented datum. -/
noncomputable def referenceLatticeOrientedMatrix (D : AdaptedInfraredCutoffData) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  referenceLatticeAdaptedMatrix (referenceLatticeOriented D)

/-- **`Δ = det A > 0` for the oriented datum**, for every `D`; no sign premise. -/
theorem referenceLatticeOriented_det_pos (D : AdaptedInfraredCutoffData) :
    0 < (referenceLatticeOrientedMatrix D).det := by
  unfold referenceLatticeOrientedMatrix referenceLatticeOriented
  split_ifs with h
  · exact h
  · rw [referenceLatticeAdaptedMatrix_flavorExchange_det]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) (referenceLatticeAdaptedMatrix_det_ne_zero D))

/-- If `det A > 0` already, the oriented datum is `D` itself. -/
theorem referenceLatticeOriented_of_det_pos {D : AdaptedInfraredCutoffData}
    (h : 0 < (referenceLatticeAdaptedMatrix D).det) : referenceLatticeOriented D = D := by
  simp [referenceLatticeOriented, h]

theorem referenceLatticeOriented_shell_chi (D : AdaptedInfraredCutoffData) :
    (referenceLatticeOriented D).shell.chi = D.shell.chi := by
  unfold referenceLatticeOriented
  split_ifs <;> rfl

theorem referenceLatticeOriented_shell_dStar (D : AdaptedInfraredCutoffData) :
    (referenceLatticeOriented D).shell.dStar = D.shell.dStar := by
  unfold referenceLatticeOriented
  split_ifs <;> rfl

/-- The oriented datum carries the same admissible profile. -/
theorem referenceLatticeOriented_profile (D : AdaptedInfraredCutoffData) :
    (referenceLatticeOriented D).shell.referenceLatticeProfile =
      D.shell.referenceLatticeProfile := by
  unfold referenceLatticeOriented
  split_ifs <;> rfl

theorem infraredScale_referenceLatticeOriented (D : AdaptedInfraredCutoffData) (j : ℕ) :
    infraredScale (referenceLatticeOriented D).shell j = infraredScale D.shell j := by
  unfold referenceLatticeOriented
  split_ifs <;> rfl

theorem linearDispersion_referenceLatticeOriented (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (q : ℝ × ℝ) :
    linearDispersion (referenceLatticeOriented D).shell flavor q =
      linearDispersion D.shell (referenceLatticeOrientedFlavor D flavor) q := by
  unfold referenceLatticeOriented referenceLatticeOrientedFlavor
  split_ifs <;> rfl

theorem localDispersion_referenceLatticeOriented (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (q : ℝ × ℝ) :
    localDispersion (referenceLatticeOriented D).shell flavor q =
      localDispersion D.shell (referenceLatticeOrientedFlavor D flavor) q := by
  unfold referenceLatticeOriented referenceLatticeOrientedFlavor
  split_ifs <;> rfl

theorem adaptedInfraredCutoff_referenceLatticeOriented (D : AdaptedInfraredCutoffData) (j : ℕ)
    (q : ℝ × ℝ) :
    adaptedInfraredCutoff (referenceLatticeOriented D) j q = adaptedInfraredCutoff D j q := by
  unfold referenceLatticeOriented
  split_ifs
  · rfl
  · exact adaptedInfraredCutoff_referenceLatticeFlavorExchange D j q

theorem adaptedInfraredShellCutoff_referenceLatticeOriented (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredShellCutoff (referenceLatticeOriented D) j q =
      adaptedInfraredShellCutoff D j q := by
  unfold adaptedInfraredShellCutoff
  rw [adaptedInfraredCutoff_referenceLatticeOriented,
    adaptedInfraredCutoff_referenceLatticeOriented]

theorem adaptedInfraredShellMultiplier_referenceLatticeOriented (D : AdaptedInfraredCutoffData)
    (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) :
    adaptedInfraredShellMultiplier (referenceLatticeOriented D) j flavor q =
      adaptedInfraredShellMultiplier D j (referenceLatticeOrientedFlavor D flavor) q := by
  unfold referenceLatticeOriented referenceLatticeOrientedFlavor
  split_ifs
  · rfl
  · exact adaptedInfraredShellMultiplier_referenceLatticeFlavorExchange D j flavor q

theorem adaptedOuterCutoffCovariance_referenceLatticeOriented (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (x : ℝ × ℝ) :
    adaptedOuterCutoffCovariance (referenceLatticeOriented D) flavor x =
      adaptedOuterCutoffCovariance D (referenceLatticeOrientedFlavor D flavor) x := by
  unfold referenceLatticeOriented referenceLatticeOrientedFlavor
  split_ifs
  · rfl
  · exact adaptedOuterCutoffCovariance_referenceLatticeFlavorExchange D flavor x

end TiltedIsing.Impl.RG
