-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Expectations of nonnegative spectral series

Tonelli's theorem for the squared spectral norm at §6.2 [`sec:transfer-criteria`].
The a.e. summability statement rules out the divergent-series default value.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl

/-- A summable sequence of expected nonnegative energies defines an a.e. finite,
integrable spectral energy, whose expectation is its series of expectations. -/
theorem nonnegative_spectral_series_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (hpos : ∀ j ω, 0 ≤ f j ω)
    (hfi : ∀ j, Integrable (f j) μ)
    (hfs : Summable (fun j => ∫ ω, f j ω ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun j => f j ω)) ∧
      Integrable (fun ω => ∑' j, f j ω) μ ∧
      (∫ ω, ∑' j, f j ω ∂μ) = ∑' j, ∫ ω, f j ω ∂μ := by
  let F := fun ω => ∑' j, ENNReal.ofReal (f j ω)
  have hmeas : AEMeasurable F μ := by
    exact AEMeasurable.tsum (fun j => (hfi j).aemeasurable.ennreal_ofReal)
  have hlin : (∫⁻ ω, F ω ∂μ) ≠ ∞ := by
    dsimp [F]
    rw [lintegral_tsum (fun j => (hfi j).aemeasurable.ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hfi _) (.of_forall (hpos _))]
    exact hfs.tsum_ofReal_ne_top
  have hs : ∀ᵐ ω ∂μ, Summable (fun j => f j ω) := by
    filter_upwards [ae_lt_top' hmeas hlin] with ω hω
    let g : ℕ → NNReal := fun j => ⟨f j ω, hpos j ω⟩
    have heq (j : ℕ) : ENNReal.ofReal (f j ω) = (g j : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (hpos j ω)
    have hg : (∑' j, (g j : ℝ≥0∞)) ≠ ∞ := by simpa only [F, heq] using hω.ne
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hg)
  have heq : (fun ω => (F ω).toReal) =ᵐ[μ] (fun ω => ∑' j, f j ω) := by
    filter_upwards [hs] with ω hω
    dsimp [F]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hpos · ω) hω]
    exact ENNReal.toReal_ofReal (tsum_nonneg (hpos · ω))
  have hint : Integrable (fun ω => ∑' j, f j ω) μ :=
    (integrable_toReal_of_lintegral_ne_top hmeas hlin).congr heq
  refine ⟨hs, hint, ?_⟩
  symm
  apply integral_tsum_of_summable_integral_norm hfi
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _ _)] using hfs

/-- Squared `L²` norm is the expected squared scalar representative. -/
theorem integral_sq_Lp_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Lp ℝ 2 μ) : (∫ ω, (v ω) ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  calc
    _ = ∫ ω, inner ℝ (v ω) (v ω) ∂μ := by
      congr 1
      funext ω
      simp [real_inner_self_eq_norm_sq]
    _ = inner ℝ v v := (L2.inner_def v v).symm
    _ = _ := real_inner_self_eq_norm_sq _

end TiltedIsing.Impl
