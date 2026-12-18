-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # The centered Taylor estimate for the deleted-determinant cells -/

public section

namespace TiltedIsing.Impl.Transfer

open Set

private theorem iteratedDeriv_affineLine (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (x v : ℝ × ℝ) (t : ℝ) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv j (fun t : ℝ => f (x + t • v)) t =
      iteratedFDeriv ℝ j f (x + t • v) (fun _ => v) := by
  let S : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.toSpanSingleton ℝ v
  have hg : ContDiff ℝ 3 (fun w : ℝ × ℝ => f (x + w)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv j ((fun w => f (x + w)) ∘ S) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, S.iteratedFDeriv_comp_right hg t (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [S]

private theorem rgTaylor_affineLine (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (x v : ℝ × ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ M) :
    |f (x + v) - f x -
      iteratedFDeriv ℝ 1 f x (fun _ => v) -
      iteratedFDeriv ℝ 2 f x (fun _ => v) / 2| ≤ M * ‖v‖^3 / 6 := by
  let g := fun t : ℝ => f (x + t • v)
  have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (n := 2) (x₀ := 0) (x := 1) (by norm_num) hg.contDiffOn
  rw [uIoo_of_le zero_le_one] at ht
  rw [uIcc_of_le zero_le_one] at h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j g (Icc 0 1) 0 =
        iteratedFDeriv ℝ j f x (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_le (by exact_mod_cast hj)).contDiffAt h0]
    simpa [g] using iteratedDeriv_affineLine f hf x v 0 hj
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    hd 2 (by decide), hd 1 (by decide)] at h
  norm_num [g, smul_eq_mul] at h
  have hval : f (x + v) - f x - iteratedFDeriv ℝ 1 f x (fun _ => v) -
      iteratedFDeriv ℝ 2 f x (fun _ => v) / 2 = iteratedDeriv 3 g t / 6 := by
    rw [iteratedFDeriv_one_apply]
    change _ = iteratedDeriv 3 (fun t : ℝ => f (x + t • v)) t / 6
    linarith only [h]
  rw [hval, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [show iteratedDeriv 3 g t = iteratedFDeriv ℝ 3 f (x + t • v) (fun _ => v) from
    iteratedDeriv_affineLine f hf x v t le_rfl]
  rw [← Real.norm_eq_abs]
  have hn : ‖iteratedFDeriv ℝ 3 f (x + t • v) (fun _ => v)‖ ≤
      ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ * ‖v‖^3 := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ 3 f (x + t • v)).le_opNorm (fun _ => v)
  exact hn.trans
    (mul_le_mul_of_nonneg_right (hM t (Ioo_subset_Icc_self ht)) (by positivity))

/-- Pairing opposite displacements cancels the linear term in the centered
cell. The remaining Hessian term has a cubic error. This is used in the Lean proof of
Lemma 5.38 [`lem:deleted-determinant-comparison`], which compares the grid sums cell by cell; the paper's
proof uses Fourier summation on the shifted grid instead. -/
theorem rgCenteredTaylor_le (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (x v : ℝ × ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ M) :
    |(f (x + v) + f (x - v)) / 2 - f x -
      iteratedFDeriv ℝ 2 f x (fun _ => v) / 2| ≤ M * ‖v‖^3 / 6 := by
  have hp := rgTaylor_affineLine f hf x v fun t ht =>
    hM t ⟨by linarith [ht.1], ht.2⟩
  have hn := rgTaylor_affineLine f hf x (-v) fun t ht => by
    rw [smul_neg, ← neg_smul]
    exact hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsign (j : ℕ) :
      (iteratedFDeriv ℝ j f x) (fun _ => -v) =
        (-1 : ℝ)^j * iteratedFDeriv ℝ j f x (fun _ => v) := by
    rw [show (fun _ : Fin j => -v) = fun i : Fin j => (-1 : ℝ) • (fun _ : Fin j => v) i
        from funext (fun _ => by simp),
      ContinuousMultilinearMap.map_smul_univ]
    simp [smul_eq_mul]
  rw [hsign 1, hsign 2, norm_neg, ← sub_eq_add_neg] at hn
  have he := abs_add_le
    (f (x + v) - f x - iteratedFDeriv ℝ 1 f x (fun _ => v) -
      iteratedFDeriv ℝ 2 f x (fun _ => v) / 2)
    (f (x - v) - f x - (-1 : ℝ)^1 * iteratedFDeriv ℝ 1 f x (fun _ => v) -
      (-1 : ℝ)^2 * iteratedFDeriv ℝ 2 f x (fun _ => v) / 2)
  have hsum := he.trans (add_le_add hp hn)
  rw [show (f (x + v) + f (x - v)) / 2 - f x - iteratedFDeriv ℝ 2 f x (fun _ => v) / 2 =
      (f (x + v) - f x - iteratedFDeriv ℝ 1 f x (fun _ => v) -
        iteratedFDeriv ℝ 2 f x (fun _ => v) / 2 +
      (f (x - v) - f x - (-1 : ℝ)^1 * iteratedFDeriv ℝ 1 f x (fun _ => v) -
        (-1 : ℝ)^2 * iteratedFDeriv ℝ 2 f x (fun _ => v) / 2)) / 2 by ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hsum]

/-- Sampling the Hessian anywhere in a convex cell costs at most the
third-derivative bound times the cell diameter. This is used in the Lean cell-by-cell proof of
Lemma 5.38 [`lem:deleted-determinant-comparison`]; the paper's proof uses Fourier summation on the shifted
grid instead. -/
theorem rgHessian_sub_le_of_thirdDerivative
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {M : ℝ}
    (hM : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ M * ‖y - x‖ := by
  apply hS.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable_iteratedFDeriv (m := 2) (by norm_num) z)
    _ hx hy
  intro z hz
  rw [norm_fderiv_iteratedFDeriv]
  exact hM z hz

end TiltedIsing.Impl.Transfer

end
