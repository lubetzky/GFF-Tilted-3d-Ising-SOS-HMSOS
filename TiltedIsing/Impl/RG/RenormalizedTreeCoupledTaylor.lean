-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeTemperate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Taylor gains on the coupled child tests

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. An internal R differentiates the whole coupled test,
including shell factors and the remaining contractions. These estimates
therefore use its actual directional derivatives. They do not identify
the subtraction with a Fourier phase remainder independent of the child.
The absolute constant one suffices for the source's unspecified C.
-/

public section
open Classical
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Second-order Taylor gain for an actual complex-valued coupled path,
with all derivatives taken before any spatial summation. -/
theorem renormalizedCoupledPath_second_gain
    (f f' f'' : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f'' t‖ ≤ M) :
    ‖f 1 - f 0 - f' 0‖ ≤ M := by
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖f' t - f' 0‖ ≤ M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u (_ : u ∈ Set.Icc (0 : ℝ) 1) => (hf' u).hasDerivWithinAt)
      (fun u hu => hb u ⟨hu.1, hu.2.le⟩) t ht
    exact h.trans (by nlinarith [ht.2])
  let g : ℝ → ℂ := fun t => f t - f 0 - (t : ℂ) * f' 0
  have hg (t : ℝ) : HasDerivAt g (f' t - f' 0) t := by
    convert ((hf t).sub_const (f 0)).sub
      ((hasDerivAt_id t).ofReal_comp.mul_const (f' 0)) using 1 <;>
      (try funext u) <;> simp [g, Pi.sub_apply]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => hfirst t ⟨ht.1, ht.2.le⟩)
  simpa [g] using h

/-- Directional derivatives along the actual affine Taylor path. -/
theorem renormalizedAffineTest_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (hF : Differentiable ℝ F) (c d : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => F (c + u • d)) (fderiv ℝ F (c + t • d) d) t := by
  have hp : HasDerivAt (fun u : ℝ => c + u • d) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add c)
  simpa only [Function.comp_def] using (hF _).hasFDerivAt.comp_hasDerivAt t hp

/-- The quartic R gain acts on the coupled test, including shell lines.
The factor ‖x−collapsed x‖ is a spatial moment of that actual test. -/
theorem renormalizedCoupledTest_quartic_gain
    (α : Fin 4 → Fin 4) (hα : Function.Injective α)
    (F : RenormalizedTest 4) (hF : Differentiable ℝ F)
    (x : RenormalizedPositions 4) {M : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ F (renormalizedTaylorPath x t)‖ ≤ M) :
    ‖renormalizedTestRemainder 4 α F x‖ ≤ M * ‖x - renormalizedCollapsed x‖ := by
  let c := renormalizedCollapsed x
  let d := x - c
  have hd (t : ℝ) := renormalizedAffineTest_hasDerivAt F hF c d t
  have heq (t : ℝ) : c + t • d = renormalizedTaylorPath x t := by
    funext i
    rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => (ContinuousLinearMap.le_opNorm _ d).trans
      (mul_le_mul_of_nonneg_right (by simpa only [heq] using hb t ⟨ht.1, ht.2.le⟩)
        (norm_nonneg d)))
  simpa [c, d, renormalizedTestRemainder, renormalizedTestLocalization, hα] using h

/-- The quadratic R gain on the actual coupled test. Its full second
spatial derivative occurs in the bound. In particular, derivatives of
shell factors created by a child localization are retained. -/
theorem renormalizedCoupledTest_quadratic_gain
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α)
    (F : RenormalizedTest 2) (hF : ContDiff ℝ ∞ F)
    (x : RenormalizedPositions 2) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ F) (renormalizedTaylorPath x t)‖ ≤ M) :
    ‖renormalizedTestRemainder 2 α F x‖ ≤ M * ‖x - renormalizedCollapsed x‖ ^ 2 := by
  let c := renormalizedCollapsed x
  let d := x - c
  let f : ℝ → ℂ := fun t => F (c + t • d)
  let f' : ℝ → ℂ := fun t => fderiv ℝ F (c + t • d) d
  let f'' : ℝ → ℂ := fun t => (fderiv ℝ (fderiv ℝ F) (c + t • d) d) d
  have hFd := hF.differentiable (by simp)
  have hFdd := (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiable (by simp)
  have hf (t : ℝ) : HasDerivAt f (f' t) t :=
    renormalizedAffineTest_hasDerivAt F hFd c d t
  have hf' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have hp := hFdd (c + t • d) |>.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add c)
    simpa [f', f'', Function.comp_def] using
      hp.clm_apply (hasDerivAt_const t d)
  have heq (t : ℝ) : c + t • d = renormalizedTaylorPath x t := by
    funext i
    rfl
  have hb' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖f'' t‖ ≤ M * ‖d‖ ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ F) (c + t • d) d‖ * ‖d‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (c + t • d)‖ * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M * ‖d‖) * ‖d‖ := by
        gcongr
        simpa only [heq] using hb t ht
      _ = _ := by ring
  have hh := renormalizedCoupledPath_second_gain f f' f''
    (mul_nonneg hM (sq_nonneg _)) hf hf' hb'
  rw [renormalizedTestRemainder, renormalizedTestLocalization, if_pos hα,
    renormalizedTaylorPath_deriv F hFd x]
  simpa [f, f', c, d, sub_add_eq_sub_sub] using hh

end TiltedIsing.Impl.RG
