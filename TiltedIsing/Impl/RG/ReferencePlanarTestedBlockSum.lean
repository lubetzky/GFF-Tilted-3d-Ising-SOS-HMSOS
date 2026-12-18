-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarShellBlockDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionFinite
import Mathlib.Tactic

/-! # Testing the actual shell increment block by block -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- A fixed signed test pairs the shell increment as the finite sum of
normalized block-difference pairings. The common Haar area is kept
outside each pairing so the placement limit applies termwise. -/
theorem referencePlanar_torusShellIncrement_wrappedPair_eq_sum
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (hM : h + (N : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let block (l : ℤ) (s : ℕ) (S : A) :=
      referenceUV_torusShellBlockContraction L hL M l s N v S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α
    let test := referenceUV_wrappedCoefficientReanchor L₀ j
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, F x ∂[mul; test (
      referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+N) j -
      referenceUV_torusCoefficient (r := r) L hL v χ α M h N j)]) =
      ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ *
        (∫ᵛ x, F x ∂[mul; test (wrap (block (h-1) 1 S - block h 0 S))]) := by
  classical
  intro A block test wrap mul
  have he := referencePlanar_torusShellIncrement_eq_blockDifferences (r := r)
    L hL M h N hM v hv χ u α j
  dsimp only at he
  rw [he]
  let Δ (S : A) := block (h-1) 1 S - block h 0 S
  change (∫ᵛ x, F x ∂[mul; test (∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ • wrap (Δ S))]) = _
  have hc : (((L^2)⁻¹ : ℝ) : ℂ) = ((L : ℂ)^2)⁻¹ := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  have hsmul (W : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
      ((L : ℂ)^2)⁻¹ • W = ((L^2)⁻¹ : ℝ) • W := by
    rw [← hc]
    ext s hs
    simp only [smul_apply, smul_eq_mul, Complex.real_smul]
  simp only [test, map_sum, referenceUV_wrappedCoefficientReanchor_smul]
  have hfin (S : A) (l : ℤ) (s : ℕ) : IsFiniteMeasure (block l s S).variation :=
    referenceUV_torusShellBlockContraction_finiteVariation L hL M l s N v hv S.val _ χ u α
  have hΔ (S : A) : IsFiniteMeasure (Δ S).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hwrap (S : A) : IsFiniteMeasure (wrap (Δ S)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j (Δ S))
  have htest (S : A) : IsFiniteMeasure (test (wrap (Δ S))).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L₀ j (wrap (Δ S)))
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun S _ => ?_)]
  · simp only [hsmul, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, hc, Δ]
  · rw [hsmul]
    have : IsFiniteMeasure (((L^2)⁻¹ : ℝ) • test (wrap (Δ S))).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    exact Integrable.of_bound hF.aestronglyMeasurable B (Eventually.of_forall hB)

end TiltedIsing.Impl.RG
