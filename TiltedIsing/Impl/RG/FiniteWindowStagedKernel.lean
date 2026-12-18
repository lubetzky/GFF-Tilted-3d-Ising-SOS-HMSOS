-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
public import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
public import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.Tactic

/-! # Contracting legs of a kernel against a weight 

The kernel of a Wick-contracted term is the push-forward, under the restriction of the positions
to the surviving legs, of the original kernel weighted by the contraction weight. Its total
variation is at most the sup norm of the weight times that of the original kernel, and tests
against it are integrals of the pulled-back test times the weight
(`referenceUV_pair_weightedPushforward`, repository). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Restriction of a configuration of `f` leg positions to the legs `e : Fin f' → Fin f`. -/
def keepLegs {f f' : ℕ} (e : Fin f' → Fin f) : Pos f 0 → Pos f' 0 :=
  fun x s => x (Sum.map e id s)

theorem measurable_keepLegs {f f' : ℕ} (e : Fin f' → Fin f) : Measurable (keepLegs e) :=
  Measurable.of_eval fun s => measurable_pi_apply _

/-- **Contraction of a kernel against a bounded weight** (PROVEN): the contracted kernel has
finite variation, total variation at most `M` times the original, and integrates a bounded
measurable test of the surviving legs as the original kernel integrates the pulled-back test times
the weight. -/
theorem exists_contractedKernel {f f' : ℕ} (e : Fin f' → Fin f) (K : VM f 0)
    [IsFiniteMeasure K.variation] (D : Pos f 0 → ℂ) (hD : Measurable D) (M : ℝ)
    (hM : ∀ x, ‖D x‖ ≤ M) :
    ∃ K' : VM f' 0, IsFiniteMeasure K'.variation ∧
      K'.variation Set.univ ≤ ENNReal.ofReal M * K.variation Set.univ ∧
      ∀ G : Pos f' 0 → ℂ, Measurable G → ∀ C : ℝ, (∀ y, ‖G y‖ ≤ C) →
        ∫ᵛ y, G y ∂[ContinuousLinearMap.mul ℝ ℂ; K'] =
          ∫ᵛ x, (G (keepLegs e x) * D x) ∂[ContinuousLinearMap.mul ℝ ℂ; K] := by
  have hDi : K.Integrable D :=
    Integrable.of_bound hD.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  have hB : ∀ a b : ℂ, ‖(ContinuousLinearMap.mul ℝ ℂ) a b‖₊ = ‖a‖₊ * ‖b‖₊ := by
    intro a b; simp [nnnorm_mul]
  set η := K.withDensity D (ContinuousLinearMap.mul ℝ ℂ) with hη
  have hfin : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation K D hDi
  refine ⟨η.map (keepLegs e), ?_, ?_, ?_⟩
  · exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  · calc (η.map (keepLegs e)).variation Set.univ ≤ (η.variation.map (keepLegs e)) Set.univ :=
          VectorMeasure.variation_map_le Set.univ
      _ = η.variation Set.univ := by
          rw [Measure.map_apply (measurable_keepLegs e) MeasurableSet.univ, Set.preimage_univ]
      _ ≤ ENNReal.ofReal M * K.variation Set.univ := by
          rw [hη, VectorMeasure.variation_withDensity hDi hB,
            VectorMeasure.variation_transpose_eq _ _ hB,
            MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          calc ∫⁻ x, ‖D x‖ₑ ∂K.variation ≤ ∫⁻ _x, ENNReal.ofReal M ∂K.variation := by
                refine lintegral_mono fun x => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hM x)
            _ = _ := by rw [lintegral_const]
  · intro G hG C hC
    exact referenceUV_pair_weightedPushforward K D hDi (keepLegs e) (measurable_keepLegs e) G hG C hC

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
