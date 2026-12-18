-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientSourceOperations
import Mathlib.Tactic

/-! # The opposite-source trace in the norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem steinerWeight_dropSourcePair {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (a : Fin f ⊕ Fin q) (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (referenceUV_dropSourcePair a x) ≤
      referenceUV_torusSteinerWeight L κ x := by
  classical
  let y := x ∘ referenceUV_keepSourcePair
  have ht : referenceUV_wrapReanchor L a (referenceUV_dropSourcePair a x) =
      referenceUV_wrapReanchor L a y := by
    funext i
    change referenceUV_squareCellLift L (referenceUV_relativeTorusPositions L a
      (referenceUV_dropSourcePair a x) i) = _
    apply congrArg (referenceUV_squareCellLift L)
    change referenceUV_toSquareTorus L (y i - y a) -
      referenceUV_toSquareTorus L (y a - y a) =
      referenceUV_toSquareTorus L (y i) - referenceUV_toSquareTorus L (y a)
    rw [sub_self, referenceUV_toSquareTorus, referenceUV_toSquareTorus]
    change _ - (0 : AddCircle L × AddCircle L) = _
    rw [sub_zero]
    exact Prod.ext (AddCircle.coe_sub L (y i).1 (y a).1) (AddCircle.coe_sub L (y i).2 (y a).2)
  have hy : referenceUV_torusSteinerWeight L κ (referenceUV_dropSourcePair a x) =
      referenceUV_torusSteinerWeight L κ y := by
    rw [← referenceUV_torusSteinerWeight_wrap L κ a (referenceUV_dropSourcePair a x), ht,
      referenceUV_torusSteinerWeight_wrap]
  rw [hy]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerTupleWeight
  apply referenceUV_steinerWeight_mono κ hκ
  · exact ⟨referenceUV_toSquareTorus L (x (referenceUV_keepSourcePair a)),
      Finset.mem_image_of_mem _ (Finset.mem_univ (referenceUV_keepSourcePair a))⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (referenceUV_keepSourcePair i))

/-- On the actual torus chart the opposite-source trace pays exactly
the source multiplicities and the supremum norm of the potential.
This is the spatial estimate of the source-contraction bound. -/
theorem referenceUV_torusSourcePairTrace_steinerVariation_le
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (χ : Fin q → Bool) (a : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let qpos := (Finset.univ.filter (fun i => χ i = true)).card
    let qneg := (Finset.univ.filter (fun i => χ i = false)).card
    (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂(referenceUV_torusSourcePairTrace L v χ a μ).variation) ≤
      ENNReal.ofReal ((qpos + 1 : ℝ)*(qneg + 1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation := by
  classical
  haveI : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  haveI : Nonempty (Fin f ⊕ Fin (q+2)) := ⟨referenceUV_keepSourcePair a⟩
  have hd : Measurable (referenceUV_sourcePairDisplacement (f := f) (q := q) L) :=
    (referenceUV_toSquareTorus_measurable L).comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have ha : Measurable (referenceUV_dropSourcePair a) :=
    (referenceUV_reanchor_measurable a).comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_keepSourcePair i))
  exact referenceUV_traceSourcePair_weightedVariation μ v hv.measurable C hC hbound _ hd _ ha _ _
    (referenceUV_torusSteinerWeight L κ) (referenceUV_torusSteinerWeight L κ)
    (referenceUV_torusSteinerWeight_measurable L κ) (referenceUV_torusSteinerWeight_measurable L κ)
    (steinerWeight_dropSourcePair L κ hκ a)

/-- A change of cutoff stays inside the trace integral and is taken
before variation. This holds even when the input charges a diagonal. -/
theorem referenceUV_torusSourcePairTrace_sub
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (μ ν : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    referenceUV_torusSourcePairTrace L v χ j (μ-ν) =
      referenceUV_torusSourcePairTrace L v χ j μ - referenceUV_torusSourcePairTrace L v χ j ν := by
  classical
  let c : ℂ := (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ)
  let F := fun x => c * v (referenceUV_sourcePairDisplacement (f := f) (q := q) L x)
  have hm : Measurable F := measurable_const.mul (hv.measurable.comp
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi (τ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure τ.variation] : τ.Integrable F := by
    apply Integrable.of_bound hm.aestronglyMeasurable (‖c‖*K)
    filter_upwards with x
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _ (Set.mem_univ _)) (norm_nonneg _)
  have : IsFiniteMeasure (μ-ν).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hd : Measurable (referenceUV_dropSourcePair j) :=
    (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_keepSourcePair i))
  ext A hA
  rw [sub_apply, referenceUV_torusSourcePairTrace_apply L v χ j (μ-ν) A hA F rfl (hi _),
    referenceUV_torusSourcePairTrace_apply L v χ j μ A hA F rfl (hi _),
    referenceUV_torusSourcePairTrace_apply L v χ j ν A hA F rfl (hi _), VectorMeasure.restrict_sub,
    VectorMeasure.integral_sub_vectorMeasure (hi μ).restrict (hi ν).restrict]

end TiltedIsing.Impl.RG
