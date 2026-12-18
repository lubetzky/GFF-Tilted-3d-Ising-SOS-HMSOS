-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProjectionMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitPinning
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.Tactic

/-! # The smoothed product bound on the actual two-source family -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A pinned scalar source product has finite total variation. -/
theorem referenceUV_torusScalarProduct_finiteVariation
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin 0 ⊕ Fin 2) (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    IsFiniteMeasure (referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) L v j μ ν).variation := by
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let D (x : ℝ × ℝ) := v (referenceUV_toSquareTorus L (-x))
  let R := referenceUV_restoreSourceProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) j
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hD : Integrable D m := Integrable.of_bound
    (hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp measurable_neg)).aestronglyMeasurable
      K (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))
  let U := referenceUV_joinCoefficients μ ν m D R
  have : IsFiniteMeasure U.variation := referenceUV_joinCoefficients_finite μ ν m D hD R
  change IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor L j U).variation
  exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j U)

private theorem scalarWord_sumMass_le {A G : Type*} [MeasurableSpace G]
    (w : G → ℝ≥0∞) (S : Finset A) (U : A → VectorMeasure G ℂ) :
    (∫⁻ x, w x ∂(∑ i ∈ S, U i).variation) ≤ ∑ i ∈ S, ∫⁻ x, w x ∂(U i).variation :=
  (lintegral_mono' (VectorMeasure.variation_finsetSum_le S U) le_rfl).trans_eq
    (lintegral_finsetSum_measure S w (fun i => (U i).variation))

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordered scalar product at a fixed coupling degree
is bounded by the convolution of the smoothed source masses. -/
theorem referenceUV_torusOrderedScalarProduct_smoothedVariation_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z) (κ : ℝ) (hκ : 0 ≤ κ)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let w := referenceUV_torusScalarEdgeWeight L κ
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    (∫⁻ z, w z ∂(S (∑ k ∈ Finset.range (r+1), referenceUV_torusPinnedSourceSplitTerm
      (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r k L hL M h n v χ α j)).variation) ≤
      ∑ k ∈ Finset.range (r+1), y k * y (r-k) := by
  intro S w y
  rw [map_sum]
  refine (scalarWord_sumMass_le w _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  let χ₁ := referenceUV_appendMarkedColor (χ ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true
  let χ₂ := referenceUV_appendMarkedColor (χ ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false
  let β : Fin 0 → Bool × Bool := Fin.elim0
  let μ := referenceUV_torusCoefficient (r := k) L hL v χ₁ β M h n (.inr 1)
  let ν := referenceUV_torusCoefficient (r := r-k) L hL v χ₂ β M h n (.inr 1)
  let U := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j μ ν
  have : IsFiniteMeasure μ.variation :=
    referenceUV_torusCoefficient_finiteVariation (r := k) L hL v χ₁ β M h n _
  have : IsFiniteMeasure ν.variation :=
    referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v χ₂ β M h n _
  have : IsFiniteMeasure U.variation := referenceUV_torusScalarProduct_finiteVariation L v hv j μ ν
  have hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := k) L hL v hv χ₁ β M h n _
  have hν : ∀ᵐ x ∂ν.variation, x (.inr 1) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r-k) L hL v hv χ₂ β M h n _
  have hB (a : Fin 0 → Bool × Bool) : a = β := funext fun i => Fin.elim0 i
  have hTerm : referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r k L hL M h n v χ α j = U := by
    unfold referenceUV_torusPinnedSourceSplitTerm U μ ν
    rw [hB (α ∘ (Fin.castAdd 0 : Fin 0 → Fin 0)), hB (α ∘ (Fin.natAdd 0 : Fin 0 → Fin 0))]
    rfl
  rw [hTerm]
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  have hprod := referenceUV_torusSmoothedScalarSourceProduct_weightedVariation_le L κ hκ v hv hev j μ ν hμ hν
  dsimp only at hprod
  rw [show S U = referenceUV_torusScalarConvolution L (U.map (referenceUV_torusScalarDisplacement L))
      (volume.withDensityᵥ v) from referenceUV_torusScalarSmoothDisplacement_apply L _ U]
  refine hprod.trans (mul_le_mul' ?_ ?_)
  · exact referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass k L hL M h n v hv κ χ₁ (.inr 1)
  · exact referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass (r-k) L hL M h n v hv κ χ₂ (.inr 1)

set_option backward.isDefEq.respectTransparency false in
/-- The signed projection preserves the ordered convolution bound
of the smoothed two-source product. -/
theorem referenceUV_torusScalarSplitProduct_smoothedVariation_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z) (κ : ℝ) (hκ : 0 ≤ κ)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let w := referenceUV_torusScalarEdgeWeight L κ
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    (∫⁻ z, w z ∂(S (referenceUV_torusPinnedSourceSplitProduct
      (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL M h n v χ α j)).variation) ≤
      ∑ k ∈ Finset.range (r+1), y k * y (r-k) := by
  classical
  intro S w y
  let W c b a := ∑ k ∈ Finset.range (r+1), referenceUV_torusPinnedSourceSplitTerm
    (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r k L hL M h n v c b a
  have hf (c : Fin 2 → Bool) (b : Fin 0 → Bool × Bool) (a : Fin 0 ⊕ Fin 2) :
      IsFiniteMeasure (W c b a).variation := by
    let P (k : ℕ) := referenceUV_torusPinnedSourceSplitTerm (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r k L hL M h n v c b a
    have hP k : IsFiniteMeasure (P k).variation := by
      unfold P referenceUV_torusPinnedSourceSplitTerm
      have := referenceUV_torusCoefficient_finiteVariation (r := k) L hL v
        (referenceUV_appendMarkedColor (c ∘ (Fin.castAdd 1 : Fin 1 → Fin 2)) true)
        (b ∘ (Fin.castAdd 0 : Fin 0 → Fin 0)) M h n (.inr (Fin.last 1))
      have := referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v
        (referenceUV_appendMarkedColor (c ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) false)
        (b ∘ (Fin.natAdd 0 : Fin 0 → Fin 0)) M h n (.inr (Fin.last 1))
      exact referenceUV_torusScalarProduct_finiteVariation L v hv a _ _
    have : IsFiniteMeasure (∑ k ∈ Finset.range (r+1), (P k).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ => (hP k).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ P)
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  have H := referenceUV_torusScalarSmoothDisplacement_project_le L κ v hv hev W hf χ α j
  dsimp only at H
  let E := ∑ k ∈ Finset.range (r+1), y k * y (r-k)
  have hW c b a : (∫⁻ z, w z ∂(S (W c b a)).variation) ≤ E :=
    referenceUV_torusOrderedScalarProduct_smoothedVariation_le r L hL M h n v hv hev κ hκ c b a
  refine H.trans ?_
  calc
    _ ≤ ‖((2 : ℂ)⁻¹)‖ₑ * ∑ _ : Equiv.Perm (Fin 0), ∑ _ : Equiv.Perm (Fin 2), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ => hW _ _ _)
    _ = E := by
      have hc : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm, Complex.norm_two]; norm_num
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_zero, one_nsmul, Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TiltedIsing.Impl.RG
