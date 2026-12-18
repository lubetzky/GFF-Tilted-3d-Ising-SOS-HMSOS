-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroEndpoint
import Mathlib.Tactic

/-! # Removing the coupling factor from the endpoint series

For nonzero coupling the frame series is the shifted endpoint series divided
by the coupling. This transfers a cutoff limit without interchanging limits.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The unshifted absolutely convergent series is the shifted series divided
by the nonzero coupling. -/
theorem referencePlanar_frameSum_eq_inv_smul_shifted
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (g : ℂ) (hg : g ≠ 0)
    (hu : (∑' n, (g^n • μ n).variation univ) ≠ ⊤)
    (hs : (∑' n, (g^(n+1) • μ n).variation univ) ≠ ⊤) :
    referenceUV_sumCoefficients (fun n => g^n • μ n) hu =
      g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • μ n) hs := by
  ext S hS
  simp only [referenceUV_sumCoefficients, VectorMeasure.smul_apply, smul_eq_mul]
  calc
    (∑' n, g^n * μ n S) = ∑' n, g⁻¹ * (g^(n+1) * μ n S) := by
      apply tsum_congr
      intro n
      rw [pow_succ]
      simp [hg, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := tsum_mul_left

/-- A shifted cutoff-series limit implies the unshifted frame limit at
nonzero coupling, with the endpoint scaled by the inverse coupling. -/
theorem referencePlanar_frameLimit_of_shifted
    {X : Type*} [MeasurableSpace X] (μ : ℕ → ℕ → VectorMeasure X ℂ)
    (g : ℂ) (hg : g ≠ 0)
    (hu : ∀ N, (∑' n, (g^n • μ N n).variation univ) ≠ ⊤)
    (hs : ∀ N, (∑' n, (g^(n+1) • μ N n).variation univ) ≠ ⊤)
    (ν : VectorMeasure X ℂ)
    (hlim : ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients (fun n => g^(n+1) • μ N n) (hs N) S)
      Filter.atTop (nhds (ν S))) :
    ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients (fun n => g^n • μ N n) (hu N) S)
      Filter.atTop (nhds ((g⁻¹ • ν) S)) := by
  intro S hS
  have H := (tendsto_const_nhds (x := g⁻¹) (f := Filter.atTop)).mul (hlim S hS)
  simp only [VectorMeasure.smul_apply, smul_eq_mul] at H ⊢
  convert H using 1
  ext N
  exact congrArg (fun m : VectorMeasure X ℂ => m S)
    (referencePlanar_frameSum_eq_inv_smul_shifted (μ N) g hg (hu N) (hs N))

end TiltedIsing.Impl.RG
