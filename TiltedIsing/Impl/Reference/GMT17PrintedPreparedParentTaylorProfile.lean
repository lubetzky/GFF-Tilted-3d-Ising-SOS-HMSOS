-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
public import TiltedIsing.Impl.RG.CriticalFlowCausalShells
import Mathlib.Tactic

/-! # Profile alignment at the actual positive Taylor shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT17NativeShell
open Filter
open scoped Topology

private theorem adaptedCutoff_scaled (D : AdaptedInfraredCutoffData)
    (j : ℕ) (p : ℝ × ℝ) :
    adaptedInfraredCutoff D j (D.A.symm (infraredScale D.shell j • p)) = D.shell.chi p := by
  have hs : infraredScale D.shell j ≠ 0 := (div_pos D.shell.dStar.property (by positivity)).ne'
  unfold adaptedInfraredCutoff
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem adaptedBand_middle (D : AdaptedInfraredCutoffData) (j : ℕ) :
    let q := D.A.symm (infraredScale D.shell (j + 1) • ((3 / 2 : ℝ), (0 : ℝ)))
    adaptedInfraredShellCutoff (criticalHalfCutoff D) j q = D.shell.chi (3 / 2, 0) := by
  intro q
  unfold adaptedInfraredShellCutoff
  rw [criticalHalfCutoff_cutoff, criticalHalfCutoff_cutoff]
  have h₀ : adaptedInfraredCutoff D (j + 1) q = D.shell.chi (3 / 2, 0) :=
    adaptedCutoff_scaled D (j + 1) _
  have hq : q = D.A.symm (infraredScale D.shell (j + 2) • ((3 : ℝ), (0 : ℝ))) := by
    simp only [q, infraredScale_succ D.shell (j + 1)]
    congr 1
    ext <;> simp [smul_eq_mul] <;> ring
  have h₁ : adaptedInfraredCutoff D (j + 2) q = 0 := by
    rw [hq, adaptedCutoff_scaled]
    exact D.shell.chi_zero _ (by norm_num [momentumNorm])
  rw [h₀, h₁, sub_zero]

/-- In the common (C.3) profile the exact scalar dilation agrees
with every cutoff at every momentum, including its transition. -/
theorem preparedParentTaylorNativeCutoff_eq (D : AdaptedInfraredCutoffData)
    (k : ℕ) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let q := A.A.symm ((3 * D.shell.dStar.val / Real.pi) • p)
    adaptedInfraredCutoff A k q = cutoff k p := by
  intro A q
  let c := 3 * D.shell.dStar.val / Real.pi
  have hd := D.shell.dStar.property
  have hπ := Real.pi_pos
  have ht : (infraredScale A.shell k)⁻¹ * c = (3 / Real.pi) * (2 : ℝ) ^ k := by
    change (D.shell.dStar.val / (2 : ℝ) ^ k)⁻¹ * (3 * D.shell.dStar.val / Real.pi) = _
    rw [inv_div]
    field_simp [hd.ne', hπ.ne']
  unfold adaptedInfraredCutoff
  change unitProfile (A.A ((infraredScale A.shell k)⁻¹ • A.A.symm (c • p))) = cutoff k p
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, ht]
  unfold unitProfile cutoff
  congr 1
  have hb : 0 ≤ (3 / Real.pi) * (2 : ℝ) ^ k := by positivity
  have hnorm : momentumNorm (((3 / Real.pi) * (2 : ℝ) ^ k) • p) =
      ((3 / Real.pi) * (2 : ℝ) ^ k) * momentumNorm p := by
    generalize ((3 / Real.pi) * (2 : ℝ) ^ k) = b at hb ⊢
    unfold momentumNorm
    have he : (b • p).1 ^ 2 + (b • p).2 ^ 2 = b ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  rw [hnorm]
  field_simp [hπ.ne']

/-- The positive Taylor step uses the same two (C.3) radii after
dilation. The half-cutoff shift is included explicitly. -/
theorem preparedParentTaylorNativeBand_eq (D : AdaptedInfraredCutoffData)
    (j : ℕ) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let q := A.A.symm ((3 * D.shell.dStar.val / Real.pi) • p)
    adaptedInfraredShellCutoff (criticalHalfCutoff A) j q = shell (j + 1) p := by
  intro A q
  unfold adaptedInfraredShellCutoff
  rw [criticalHalfCutoff_cutoff, criticalHalfCutoff_cutoff,
    preparedParentTaylorNativeCutoff_eq D (j + 1), preparedParentTaylorNativeCutoff_eq D (j + 2)]
  rfl

/-- On the actual positive Taylor step the entire dressed numerator
and transition factor are those of the common (C.3) shell. Its
linear dispersion stays in the physical chart's momentum units. -/
theorem preparedParentTaylorNativeAbsorbedShell_eq (D : AdaptedInfraredCutoffData)
    (j : ℕ) (Z z : ℝ) (hZ : Z ≠ 0) (ω : Fin 2) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let q := A.A.symm ((3 * D.shell.dStar.val / Real.pi) • p)
    criticalAbsorbedShell (criticalHalfCutoff A) j Z z true ω q =
      (1 + (z : ℂ)) * (shell (j + 1) p : ℂ) /
        ((1 + (z : ℂ) * (cutoff (j + 1) p : ℂ)) * linearDispersion A.shell ω q) := by
  intro A q
  have hχ : adaptedInfraredCutoff (criticalHalfCutoff A) j q = cutoff (j + 1) p :=
    (criticalHalfCutoff_cutoff A j q).trans (preparedParentTaylorNativeCutoff_eq D (j + 1) p)
  have hf : adaptedInfraredShellCutoff (criticalHalfCutoff A) j q = shell (j + 1) p :=
    preparedParentTaylorNativeBand_eq D j p
  have hlin : linearDispersion (criticalHalfCutoff A).shell ω q = linearDispersion A.shell ω q := rfl
  rw [criticalAbsorbedShell_formula _ _ _ _ hZ, hχ, hf, hlin]
  simp only [ite_true, add_zero, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  rw [mul_assoc, mul_div_assoc]
  have hZ' : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  have hc (a b : ℂ) : (Z : ℂ) * (a / ((Z : ℂ) * b)) = a / b := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hZ']
  rw [← mul_assoc (Z : ℂ), mul_comm (Z : ℂ), mul_assoc, mul_assoc (Z : ℂ), hc]

/-- The native and Taylor bands agree at the midpoint on the actual
 inner step when the physical chart uses the common (C.3) profile. -/
theorem preparedParentTaylorNativeBand_middle (D : AdaptedInfraredCutoffData) (j : ℕ) :
    let A := physicalNativeShellChart D
    let q := A.A.symm (infraredScale A.shell (j + 1) • ((3 / 2 : ℝ), (0 : ℝ)))
    adaptedInfraredShellCutoff (criticalHalfCutoff A) j q =
      shell (j + 1) (middleMomentum (j + 1)) := by
  intro A q
  rw [adaptedBand_middle]
  change unitProfile (3 / 2, 0) = _
  rw [unitProfile_middle, shell, (middleMomentum_cutoffs (j + 1)).1,
    (middleMomentum_cutoffs (j + 1)).2, sub_zero]

/-- At a chart still carrying the honeycomb profile, the numerator
difference on plateau-aligned shell midpoints is a fixed positive
constant at every positive shell. -/
theorem preparedParentTaylorLandedBand_middle_gap (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (j : ℕ) :
    let q := D.A.symm (infraredScale D.shell (j + 1) • ((3 / 2 : ℝ), (0 : ℝ)))
    adaptedInfraredShellCutoff (criticalHalfCutoff D) j q - shell (j + 1) (middleMomentum (j + 1)) =
      honeycombShellCutoff (3 / 2, 0) - 1 / 2 := by
  intro q
  rw [adaptedBand_middle, hχ, shell, (middleMomentum_cutoffs (j + 1)).1,
    (middleMomentum_cutoffs (j + 1)).2, sub_zero]

/-- The line comparison's relative quadratic gain cannot come from
an inner-shell cutoff change on a chart with the unmodified honeycomb
profile. The numerator gap already persists at zero incoming ratio. -/
theorem preparedParentTaylorLandedBand_not_quad_of_profile (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) :
    ¬ ∃ C : ℝ, ∀ j : ℕ,
      let q := D.A.symm (infraredScale D.shell (j + 1) • ((3 / 2 : ℝ), (0 : ℝ)))
      |adaptedInfraredShellCutoff (criticalHalfCutoff D) j q -
        shell (j + 1) (middleMomentum (j + 1))| ≤ C * radius (j + 1) ^ 2 := by
  rintro ⟨C, hC⟩
  have hrad : Tendsto (fun j : ℕ => radius (j + 1)) atTop (𝓝 0) := by
    have hr (k : ℕ) : radius k = (1 / 2 : ℝ) ^ k := by rw [radius, ← inv_pow, one_div]
    have hb : Tendsto radius atTop (𝓝 0) := by
      simpa only [show radius = _ from funext hr] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
    change Tendsto (radius ∘ fun j : ℕ => j + 1) atTop (𝓝 0)
    exact hb.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun j : ℕ => C * radius (j + 1) ^ 2) atTop (𝓝 0) := by
    simpa using (hrad.pow 2).const_mul C
  have hg : 0 < honeycombShellCutoff (3 / 2, 0) - 1 / 2 :=
    sub_pos.mpr landedProfile_middle
  have hz : honeycombShellCutoff (3 / 2, 0) - 1 / 2 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with j
    have hj := hC j
    dsimp only at hj
    rw [preparedParentTaylorLandedBand_middle_gap D hχ j, abs_of_pos hg] at hj
    exact hj
  exact (not_le_of_gt hg) hz

end TiltedIsing.Impl.Reference.GMT17Printed
