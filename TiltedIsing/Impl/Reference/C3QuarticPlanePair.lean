-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
import Mathlib.Tactic

/-! # The large-period limit of a pinned quartic Fourier test -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem quarticPhase_tendsto_one (n : ℤ × ℤ) (ε : Fin 4 → Bool)
    (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    Tendsto (fun T : ℝ => packet7C3QuarticFourierPhase T n ε x) atTop (𝓝 1) := by
  unfold packet7C3QuarticFourierPhase
  rw [show (1 : ℂ) = ∏ _i : Fin 4, (1 : ℂ) by simp]
  apply tendsto_finsetProd
  intro i _
  let y := if ε i then x (.inl i) else -x (.inl i)
  have he (T : ℝ) : referenceDensityTorusRawFourierPhase T n y =
      (T⁻¹ : ℝ) • referenceDensityTorusRawFourierPhase 1 n y := by
    simp [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
      referenceDensityPhysicalModeMomentum, Complex.real_smul, div_eq_mul_inv]
    ring
  have ht : Tendsto (fun T : ℝ => referenceDensityTorusRawFourierPhase T n y) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).smul_const
      (referenceDensityTorusRawFourierPhase 1 n y)
    rw [zero_smul] at h
    exact h.congr (fun T => (he T).symm)
  simpa only [Function.comp_def, Complex.exp_zero] using Complex.continuous_exp.continuousAt.tendsto.comp ht

/-- Fixed-order UV coefficients converging in total variation can be
tested against the actual moving quartic phases. The infinite-period
test of the same coefficient is its total mass. -/
theorem packet7C3QuarticPhase_pair_tendsto_mass
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (T : ι → ℝ) (hT : Tendsto T l atTop)
    (n : ℤ × ℤ) (ε : Fin 4 → Bool)
    (U : ι → VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure V.variation] (hU : ∀ᶠ t in l, IsFiniteMeasure (U t).variation)
    (hV : Tendsto (fun t => VectorMeasure.etvDist (V : VectorMeasure _ ℂ) (U t)) l (𝓝 0)) :
    Tendsto (fun t => ∫ᵛ x, packet7C3QuarticFourierPhase (T t) n ε x
      ∂[ContinuousLinearMap.mul ℝ ℂ; U t]) l (𝓝 (V Set.univ)) := by
  let F (t : ι) := packet7C3QuarticFourierPhase (T t) n ε
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hD : Tendsto (fun t => ∫ᵛ x, F t x ∂[B; V]) l (𝓝 (V Set.univ)) := by
    have he := VectorMeasure.tendsto_integral_filter_of_norm_le_const (μ := V) (B := B)
      (f := fun _ => (1 : ℂ))
      (Eventually.of_forall fun t => (quarticPhase_continuous (T t) n ε).aestronglyMeasurable)
      ⟨1, Eventually.of_forall fun t => ae_of_all _ fun x => (quarticPhase_norm (T t) n ε x).le⟩
      (ae_of_all _ fun x => (quarticPhase_tendsto_one n ε x).comp hT)
    simpa [B, ContinuousLinearMap.mul_apply'] using he
  have hreal : Tendsto (fun t => (V - U t).variation.real Set.univ) l (𝓝 0) := by
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def, VectorMeasure.etvDist] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hV
  have hE : Tendsto (fun t => (∫ᵛ x, F t x ∂[B; U t]) - ∫ᵛ x, F t x ∂[B; V]) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t => 1 * ‖B‖ * (V - U t).variation.real Set.univ)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hU] with t ht
      let instDifference : IsFiniteMeasure (V - U t).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
      have hf (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
          μ.Integrable (F t) :=
        Integrable.of_bound (quarticPhase_continuous (T t) n ε).aestronglyMeasurable 1
          (Eventually.of_forall fun x => (quarticPhase_norm (T t) n ε x).le)
      rw [norm_sub_rev, ← VectorMeasure.integral_sub_vectorMeasure (hf V) (hf (U t))]
      exact VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
        (quarticPhase_norm (T t) n ε x).le)
    · simpa only [mul_zero] using hreal.const_mul (1 * ‖B‖)
  simpa only [sub_add_cancel, zero_add] using hE.add hD

end TiltedIsing.Impl.Reference
