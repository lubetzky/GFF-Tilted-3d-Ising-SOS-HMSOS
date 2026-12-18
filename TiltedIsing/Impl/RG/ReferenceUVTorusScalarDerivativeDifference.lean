-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDerivativeMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSplitDifference
import Mathlib.Tactic

/-! # Cutoff subtraction in the actual two-source trace equation -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- At each coupling order the signed difference of the two
scalar equations is bounded by the four-source trace difference
and the two mixed difference convolutions. -/
theorem referenceUV_torusTwoSource_smoothedDerivativeDifference_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let w := referenceUV_torusScalarEdgeWeight L κ
    let y (n k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    let d (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
    let Y (n : ℕ) := referenceUV_torusSmoothedScalarCoefficient (r+1) L hL M h n v hv χ j
    let qpos := (Finset.univ.filter (fun i => χ i = true)).card
    let qneg := (Finset.univ.filter (fun i => χ i = false)).card
    let a := (2 : ℕ).choose qpos
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let Z (n : ℕ) := referenceUV_torusCoefficientMultidegree (r := r) L hL v χ'
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (referenceUV_keepSourcePair j)
    (↑(r+1 : ℕ) : ℝ≥0∞) * a * (∫⁻ z, w z ∂(Y n-Y p).variation) ≤
      (ENNReal.ofReal ((qpos + 1 : ℝ)*(qneg + 1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(Z n-Z p).variation) * (∫⁻ z, w z ∂ρ.variation) +
      ((a : ℝ≥0∞)*4) * ∑ k ∈ Finset.range (r+1), (d k*y n (r-k)+y p k*d (r-k)) := by
  intro ρ w y d Y qpos qneg a χ' Z
  let α : Fin 0 → Bool × Bool := Fin.elim0
  have := referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L ρ
  let U (n : ℕ) := referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n j
  let P (n : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1)
    (q₂ := 1) r L hL M h n v χ α j
  let T := referenceUV_torusSourcePairTrace L v χ j
  let b : ℂ := (↑(r+1) : ℂ)*(a : ℂ)
  let c : ℂ := (a : ℂ)*4
  have hZ (i : ℕ) : IsFiniteMeasure (Z i).variation := by
    unfold Z referenceUV_torusCoefficientMultidegree
    rw [VectorMeasure.variation_smul]
    have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ' α M h i (referenceUV_keepSourcePair j)
    infer_instance
  have : IsFiniteMeasure (Z n-Z p).variation := by
    have := hZ n
    have := hZ p
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hidentity (i : ℕ) (hi : h+(i : ℤ) ≤ M) : b • U i = T (Z i) + c • P i := by
    rw [show b • U i = (↑(r+1) : ℂ) • ((a : ℂ) • U i) from (smul_smul _ _ _).symm]
    exact referenceUV_torusTwoSource_couplingDerivative r L hL M h i hi v hv hev χ α j
  have htrace : T (Z n-Z p) = T (Z n)-T (Z p) := by
    have := hZ n
    have := hZ p
    exact referenceUV_torusSourcePairTrace_sub L v hv χ j (Z n) (Z p)
  have H : b • (Y n-Y p) = S (T (Z n-Z p)) + c • S (P n-P p) := by
    have he := congrArg S (congrArg₂ (· - ·) (hidentity n hn) (hidentity p hp))
    simp only [map_sub, map_smul, map_add] at he ⊢
    rw [htrace, map_sub]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub] at he
    exact he
  have hA := referenceUV_torusScalarTrace_smoothedVariation_le L v hv C hC hbound χ j κ hκ (Z n-Z p)
  have hB := referenceUV_torusScalarSplitProduct_smoothedDifference_le
    r L hL M h n p v hv hev κ hκ χ α j
  have ht (u : ℂ) (ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
      (∫⁻ z, w z ∂(u • ν).variation) = (‖u‖₊ : ℝ≥0∞) * ∫⁻ z, w z ∂ν.variation := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    rfl
  have hnrm (k : ℕ) : (‖(k : ℂ)‖₊ : ℝ≥0∞) = k := by
    rw [Complex.nnnorm_natCast, ENNReal.coe_natCast]
  have hb : (‖b‖₊ : ℝ≥0∞) = (↑(r+1 : ℕ) : ℝ≥0∞)*a := by
    unfold b
    rw [nnnorm_mul, ENNReal.coe_mul, hnrm, hnrm]
  have hc : (‖c‖₊ : ℝ≥0∞) = (a : ℝ≥0∞)*4 := by
    unfold c
    rw [nnnorm_mul, ENNReal.coe_mul, hnrm, show (4 : ℂ) = (↑(4 : ℕ) : ℂ) from rfl, hnrm]
    rfl
  calc
    _ = ∫⁻ z, w z ∂(b • (Y n-Y p)).variation := by rw [ht, hb]
    _ = ∫⁻ z, w z ∂(S (T (Z n-Z p)) + c • S (P n-P p)).variation := by rw [H]
    _ ≤ (∫⁻ z, w z ∂(S (T (Z n-Z p))).variation) + ∫⁻ z, w z ∂(c • S (P n-P p)).variation :=
      (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    _ ≤ _ := by rw [ht, hc]; exact add_le_add hA (mul_le_mul' le_rfl hB)

end TiltedIsing.Impl.RG
