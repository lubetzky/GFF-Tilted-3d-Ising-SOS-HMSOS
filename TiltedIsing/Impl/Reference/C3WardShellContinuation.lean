-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected

/-! # Holomorphic continuation of the sum of tested Ward shells

The proof of Proposition 5.50 [`thm:sharp-source-flow`]; Lemma 5.51 [`lem:reference-terminal-tail`]. The summands are the
already tested scalars. The identity theorem acts on each pair of tests.
-/

public section

open Filter Metric Set

namespace TiltedIsing.Impl.Reference

/-- Uniform normal summability of the tested shells on a common disc
extends the real Ward equality to that disc. Both Fourier test labels
can be fixed before applying the theorem. -/
theorem packet7C3_testedShellSum_eq_on_disc_of_realSlice
    {r : ℝ} (hr : 0 < r) (uv ward : ℂ → ℂ) (shell : ℕ → ℂ → ℂ)
    (hUV : AnalyticOnNhd ℂ uv (ball 0 r)) (hWard : AnalyticOnNhd ℂ ward (ball 0 r))
    (hShell : ∀ j, AnalyticOnNhd ℂ (shell j) (ball 0 r))
    {B : ℕ → ℝ} (hB : Summable B) (hbound : ∀ j g, g ∈ ball 0 r → ‖shell j g‖ ≤ B j)
    (hReal : ∀ t : ℝ, 0 < t → t < r → uv t + ∑' j, shell j t = ward t) :
    AnalyticOnNhd ℂ (fun g => uv g + ∑' j, shell j g) (ball 0 r) ∧
      EqOn (fun g => uv g + ∑' j, shell j g) ward (ball 0 r) := by
  have hU := tendstoUniformlyOn_tsum_nat hB hbound
  have hD : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ
      (fun g => ∑ j ∈ Finset.range n, shell j g) (ball 0 r) :=
    Eventually.of_forall fun n => ((Finset.range n).analyticOnNhd_fun_sum fun j _ => hShell j).differentiableOn
  have hs := (hU.tendstoLocallyUniformlyOn.differentiableOn hD isOpen_ball).analyticOnNhd isOpen_ball
  have h := hUV.add hs
  refine ⟨h, h.eqOn_of_preconnected_of_mem_closure hWard isPreconnected_ball (mem_ball_self hr) ?_⟩
  have h₀ : (0 : ℝ) ∈ closure (Ioo 0 r) := by
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩
  have hImage : (0 : ℂ) ∈ closure (Complex.ofReal '' Ioo 0 r) := by
    simpa only [Complex.ofReal_zero] using mem_closure_image Complex.continuous_ofReal.continuousAt h₀
  refine closure_mono ?_ hImage
  rintro z ⟨t, ht, rfl⟩
  exact ⟨hReal t ht.1 ht.2, fun he => ht.1.ne' (Complex.ofReal_eq_zero.mp he)⟩

end TiltedIsing.Impl.Reference
