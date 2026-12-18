-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusActualScalarProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceDerivativePinned
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import Mathlib.Tactic

/-! # Weighted scalar trace–product equation on the actual coefficients -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- A source trace against the continuous torus potential has finite variation. -/
theorem referenceUV_torusSourcePairTrace_finiteVariation
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    IsFiniteMeasure (referenceUV_torusSourcePairTrace L v χ j μ).variation := by
  let c : ℂ := (((Finset.univ.filter fun i => χ i = true).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter fun i => χ i = false).card + 1 : ℕ) : ℂ)
  let D := referenceUV_sourcePairDisplacement (f := f) (q := q) L
  let F := fun x => c * v (D x)
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hD : Measurable D := (referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hF : μ.Integrable F := Integrable.of_bound
    (measurable_const.mul (hv.measurable.comp hD)).aestronglyMeasurable (‖c‖*K)
    (Filter.Eventually.of_forall fun x => by
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK _ (Set.mem_univ _)) (norm_nonneg _))
  have : IsFiniteMeasure (μ.withDensity F B).variation := by
    rw [VectorMeasure.variation_withDensity hF (by intro a b; simp [B, nnnorm_mul]),
      VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [B, nnnorm_mul])]
    exact isFiniteMeasure_withDensity (show (∫⁻ x, ‖F x‖ₑ ∂μ.variation) < ⊤ from hF.2).ne
  change IsFiniteMeasure ((μ.withDensity F B).map (referenceUV_dropSourcePair j)).variation
  infer_instance

/-- The weighted two-source trace also pays the edge norm of the
potential used to smooth the outgoing scalar displacement. -/
theorem referenceUV_torusScalarTrace_smoothedVariation_le
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let S := referenceUV_torusScalarSmoothDisplacement L ρ
    let w := referenceUV_torusScalarEdgeWeight L κ
    let qpos := (Finset.univ.filter (fun i => χ i = true)).card
    let qneg := (Finset.univ.filter (fun i => χ i = false)).card
    (∫⁻ y, w y ∂(S (referenceUV_torusSourcePairTrace L v χ j μ)).variation) ≤
      (ENNReal.ofReal ((qpos + 1 : ℝ)*(qneg + 1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation) *
      ∫⁻ z, w z ∂ρ.variation := by
  intro ρ S w qpos qneg
  let D := referenceUV_torusScalarDisplacement L
  let τ := referenceUV_torusSourcePairTrace L v χ j μ
  have : IsFiniteMeasure τ.variation := referenceUV_torusSourcePairTrace_finiteVariation L v hv χ j μ
  haveI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  have hS : S τ = referenceUV_torusScalarConvolution L (τ.map D) ρ :=
    referenceUV_torusScalarSmoothDisplacement_apply L ρ τ
  change (∫⁻ y, w y ∂(S τ).variation) ≤ _
  rw [hS]
  refine (referenceUV_torusScalarConvolution_weightedVariation_le L κ hκ (τ.map D) ρ).trans ?_
  refine mul_le_mul' ((referenceUV_torusScalarDisplacement_weightedVariation_le L κ τ).trans ?_) le_rfl
  exact referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound χ j κ hκ μ

/-- The actual smoothed two-source coefficient satisfies the
order-by-order trace–product estimate. Both terms
use variation only after the signed coefficient identities. -/
theorem referenceUV_torusTwoSource_smoothedDerivativeVariation_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let w := referenceUV_torusScalarEdgeWeight L κ
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    let Y := referenceUV_torusSmoothedScalarCoefficient (r+1) L hL M h n v hv χ j
    let a := (2 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let qpos := (Finset.univ.filter (fun i => χ i = true)).card
    let qneg := (Finset.univ.filter (fun i => χ i = false)).card
    let μ := referenceUV_torusCoefficientMultidegree (r := r) L hL v χ'
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (referenceUV_keepSourcePair j)
    (↑(r+1 : ℕ) : ℝ≥0∞) * a * (∫⁻ z, w z ∂Y.variation) ≤
      (ENNReal.ofReal ((qpos + 1 : ℝ)*(qneg + 1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation) * (∫⁻ z, w z ∂ρ.variation) +
      ((a : ℝ≥0∞) * 4) * ∑ k ∈ Finset.range (r+1), y k * y (r-k) := by
  intro ρ w y Y a χ' qpos qneg μ
  let α : Fin 0 → Bool × Bool := Fin.elim0
  haveI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L ρ
  let U := referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n j
  let prod := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r L hL M h n v χ α j
  let T := referenceUV_torusSourcePairTrace L v χ j μ
  have hμ : IsFiniteMeasure μ.variation := by
    unfold μ referenceUV_torusCoefficientMultidegree
    rw [VectorMeasure.variation_smul]
    have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ' α M h n
      (referenceUV_keepSourcePair j)
    infer_instance
  have hr := referenceUV_torusTwoSource_couplingDerivative r L hL M h n hM v hv hev χ α j
  change (↑(r+1) : ℂ) • ((a : ℂ) • U) = T + ((a : ℂ)*4) • prod at hr
  have H := congrArg S hr
  simp only [map_add, map_smul, smul_smul] at H
  change ((↑(r+1) : ℂ)*(a : ℂ)) • Y = S T + ((a : ℂ)*4) • S prod at H
  have hA := referenceUV_torusScalarTrace_smoothedVariation_le L v hv C hC hbound χ j κ hκ μ
  have hB := referenceUV_torusScalarSplitProduct_smoothedVariation_le r L hL M h n v hv hev κ hκ χ α j
  dsimp only at hA hB
  change (∫⁻ z, w z ∂(S T).variation) ≤ _ at hA
  change (∫⁻ z, w z ∂(S prod).variation) ≤ _ at hB
  have hn (d : ℕ) : ‖(d : ℂ)‖₊ = (d : ℝ≥0) := Complex.nnnorm_natCast d
  have h₄ : ‖(4 : ℂ)‖₊ = (4 : ℝ≥0) := Complex.nnnorm_natCast 4
  have ht (c : ℂ) (ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
      (∫⁻ z, w z ∂(c • ν).variation) = (‖c‖₊ : ℝ≥0∞) * ∫⁻ z, w z ∂ν.variation := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    rfl
  calc
    _ = ∫⁻ z, w z ∂(((↑(r+1) : ℂ)*(a : ℂ)) • Y).variation := by
      rw [ht, nnnorm_mul, hn, hn, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_natCast]
    _ = ∫⁻ z, w z ∂(S T + ((a : ℂ)*4) • S prod).variation := by rw [H]
    _ ≤ (∫⁻ z, w z ∂(S T).variation) + ∫⁻ z, w z ∂(((a : ℂ)*4) • S prod).variation :=
      (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    _ ≤ _ := by
      rw [ht, nnnorm_mul, hn, h₄, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_ofNat]
      exact add_le_add hA (mul_le_mul' le_rfl hB)

end TiltedIsing.Impl.RG
