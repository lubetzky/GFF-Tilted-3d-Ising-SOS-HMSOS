-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic

/-!
# Vector-valued spatial Bessel inequality

The spatial modes in §6.2 [`sec:transfer-criteria`] have random-variable-valued coefficients.
This module proves Bessel's inequality directly for such Bochner coefficients;
no pointwise choice of representatives on the probability space is necessary.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl

variable {α H ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure α} [DecidableEq ι]

/-- The coefficient of a Hilbert-valued spatial field in a real scalar mode
(§6.2 [`sec:transfer-criteria`]). -/
noncomputable def spatialModeCoefficient (μ : Measure α) (V : α → H) (e : α → ℝ) : H :=
  ∫ u, e u • V u ∂μ

private theorem memLp_modeVector {e : α → ℝ} (he : MemLp e 2 μ) (c : H) :
    MemLp (fun u => e u • c) 2 μ := by
  refine he.of_le_mul (c := ‖c‖) (he.aestronglyMeasurable.smul_const c) ?_
  exact .of_forall fun u => by simp [norm_smul, mul_comm]

private theorem integrable_modeField {e : α → ℝ} (he : MemLp e 2 μ)
    {V : α → H} (hV : MemLp V 2 μ) : Integrable (fun u => e u • V u) μ := by
  exact memLp_one_iff_integrable.mp (he.smul hV : MemLp _ 1 μ)

private theorem inner_modeVectors {e f : α → ℝ} (he : MemLp e 2 μ)
    (hf : MemLp f 2 μ) (c d : H) :
    inner ℝ ((memLp_modeVector he c).toLp (fun u => e u • c))
      ((memLp_modeVector hf d).toLp (fun u => f u • d)) =
      (∫ u, e u * f u ∂μ) * inner ℝ c d := by
  rw [L2.inner_def]
  calc
    _ = ∫ u, (e u * f u) * inner ℝ c d ∂μ := by
      apply integral_congr_ae
      filter_upwards [(memLp_modeVector he c).coeFn_toLp,
        (memLp_modeVector hf d).coeFn_toLp] with u hu hv
      rw [hu, hv, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    _ = _ := integral_mul_const _ _

private theorem inner_modeVector_field {e : α → ℝ} (he : MemLp e 2 μ)
    {V : α → H} (hV : MemLp V 2 μ) (c : H) :
    inner ℝ ((memLp_modeVector he c).toLp (fun u => e u • c)) (hV.toLp V) =
      inner ℝ c (spatialModeCoefficient μ V e) := by
  rw [L2.inner_def, spatialModeCoefficient, ← integral_inner (integrable_modeField he hV)]
  apply integral_congr_ae
  filter_upwards [(memLp_modeVector he c).coeFn_toLp, hV.coeFn_toLp] with u hu hv
  simp [hu, hv, inner_smul_left, inner_smul_right]

/-- Finite spatial Bessel inequality for a Hilbert-valued field. The orthogonality hypothesis
is the ordinary scalar-mode orthonormality integral, independent of the random variables.
This is the finite Parseval bound used at §6.2 [`sec:transfer-criteria`]. -/
theorem spatialModeCoefficient_sum_le (μ : Measure α) {V : α → H}
    (hV : MemLp V 2 μ) (e : ι → α → ℝ) (he : ∀ j, MemLp (e j) 2 μ)
    (horth : ∀ i j, (∫ u, e i u * e j u ∂μ) = if i = j then 1 else 0)
    (S : Finset ι) :
    (∑ j ∈ S, ‖spatialModeCoefficient μ V (e j)‖ ^ 2) ≤
      ∫ u, ‖V u‖ ^ 2 ∂μ := by
  classical
  let c := fun j => spatialModeCoefficient μ V (e j)
  let q := fun j => (memLp_modeVector (he j) (c j)).toLp (fun u => e j u • c j)
  let v := hV.toLp V
  have hq (i j : ι) : inner ℝ (q i) (q j) = if i = j then ‖c i‖ ^ 2 else 0 := by
    rw [inner_modeVectors (he i) (he j), horth]
    split_ifs with h
    · subst j
      simp [real_inner_self_eq_norm_sq]
    · simp
  have hqv (j : ι) : inner ℝ (q j) v = ‖c j‖ ^ 2 := by
    rw [inner_modeVector_field (he j) hV]
    exact real_inner_self_eq_norm_sq _
  have hvq (j : ι) : inner ℝ v (q j) = ‖c j‖ ^ 2 := by
    rw [real_inner_comm, hqv]
  have hsum : inner ℝ (∑ j ∈ S, q j) (∑ j ∈ S, q j) =
      ∑ j ∈ S, ‖c j‖ ^ 2 := by
    simp_rw [sum_inner, inner_sum, hq]
    simp
  have hbound : 0 ≤ inner ℝ (v - ∑ j ∈ S, q j) (v - ∑ j ∈ S, q j) :=
    real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, sum_inner, inner_sum,
    hsum] at hbound
  simp_rw [hqv, hvq] at hbound
  have hv : inner ℝ v v = ∫ u, ‖V u‖ ^ 2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp] with u hu
    simp [v, hu, real_inner_self_eq_norm_sq]
  rw [hv] at hbound
  dsimp [c] at hbound
  linarith

/-- The Bochner coefficient energies are genuinely summable, and their total is bounded
by the spatial second moment (§6.2 [`sec:transfer-criteria`]). -/
theorem spatialModeCoefficient_summable_le (μ : Measure α) {V : α → H}
    (hV : MemLp V 2 μ) (e : ι → α → ℝ) (he : ∀ j, MemLp (e j) 2 μ)
    (horth : ∀ i j, (∫ u, e i u * e j u ∂μ) = if i = j then 1 else 0) :
    Summable (fun j => ‖spatialModeCoefficient μ V (e j)‖ ^ 2) ∧
      (∑' j, ‖spatialModeCoefficient μ V (e j)‖ ^ 2) ≤
        ∫ u, ‖V u‖ ^ 2 ∂μ := by
  have hnonneg := fun j => sq_nonneg ‖spatialModeCoefficient μ V (e j)‖
  have hfinite := spatialModeCoefficient_sum_le μ hV e he horth
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

end TiltedIsing.Impl
