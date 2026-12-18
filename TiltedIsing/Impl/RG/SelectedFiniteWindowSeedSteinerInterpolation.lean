-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed

/-! # Planar Steiner variation of the calibrated seed limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference.Packet7R1

/-- Total variation convergence of the seed rows upgrades to planar
weighted convergence at half the available exponent. An eventual cap
on the approximants and a cap on the limit pay this comparison. -/
theorem finiteWindow_seedPlanarVariation_tendsto_halfSpatialReserve
    {I ι : Type*} [Fintype I] [Nonempty I] {l : Filter ι}
    {κ : ℝ} (hκ : 0 < κ)
    (U : ι → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hU : ∀ᶠ n in l, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U n).variation ≤ B)
    (hV : ∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation ≤ B)
    (hLim : Tendsto (fun n => VectorMeasure.etvDist (U n) V) l (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂(U n - V).variation)
      l (𝓝 0) := by
  have hStrong : ∀ᶠ n in l,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U n - V).variation ≤ B+B := by
    filter_upwards [hU] with n hn
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add hn hV
  have hExp : Tendsto (fun R : ℝ => Real.exp (-κ*R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hκ)).2 tendsto_id)
  have hTail : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.exp (-κ*R)) * (B+B)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp) (Or.inr (ENNReal.add_ne_top.2 ⟨hB,hB⟩))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hHalf : 0 < ε/2 := ENNReal.half_pos (ne_of_gt hε)
  obtain ⟨R, hR, hSmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp hTail (ε/2) hHalf)).exists
  let A := ENNReal.ofReal ((1+R^2)^2 * Real.exp (κ*R))
  let a := ENNReal.ofReal (Real.exp (-κ*R))
  have hMass : Tendsto (fun n => A * (U n - V).variation univ) l (𝓝 0) := by
    simpa only [VectorMeasure.etvDist, mul_zero] using
      ENNReal.Tendsto.const_mul hLim (a := A) (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hStrong, ENNReal.tendsto_nhds_zero.mp hMass (ε/2) hHalf] with n hStrong hMass
  calc
    _ ≤ ∫⁻ x, A + a * referencePlanar_steinerWeight κ x ∂(U n - V).variation := by
      refine lintegral_mono fun x => ?_
      unfold A a referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)]
      · exact ENNReal.ofReal_le_ofReal (steinerWeight_half_le κ R hκ.le hR _)
      · unfold referenceUV_steinerWeight
        positivity
    _ = A * (U n - V).variation univ +
        a * ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U n - V).variation := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
        (referencePlanar_steinerWeight_measurable _)]
    _ ≤ ε := ((add_le_add hMass (mul_le_mul' le_rfl hStrong)).trans
      (add_le_add le_rfl hSmall)).trans_eq (ENNReal.add_halves ε)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
