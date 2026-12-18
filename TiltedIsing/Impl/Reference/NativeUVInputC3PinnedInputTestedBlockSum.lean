-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputBlockSum
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation

/-! # Testing the signed shell increment by its occupied blocks -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem finiteVariation_sum {X I : Type*} [MeasurableSpace X]
    (S : Finset I) (V : I → VectorMeasure X ℂ)
    (hV : ∀ i ∈ S, IsFiniteMeasure (V i).variation) :
    IsFiniteMeasure (∑ i ∈ S, V i).variation := by
  have : IsFiniteMeasure (∑ i ∈ S, (V i).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun i hi => (hV i hi).measure_univ_lt_top
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le S V)

private theorem placement_finiteVariation
    {b d f q : ℕ} {F Q : Fin b → ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (lo hi : ℤ)
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (Q i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (V : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    (hV : ∀ i, IsFiniteMeasure (V i).variation) :
    IsFiniteMeasure (nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u V).variation := by
  haveI (i : Fin b) : IsFiniteMeasure (V i).variation := hV i
  let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))
  let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL lo hi M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  have hD : τ.Integrable D := referenceUV_torusRestoreProduct_integrable L V D
    (placedCumulant_continuous L hL M (-nativeUVC3BandCovariance L hL lo hi M)
      β κ E ((monomialBasis d).coord u))
  have := referenceUV_withComplexDensity_finiteVariation τ D hD
  change IsFiniteMeasure (((τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
    (referenceUV_torusRetainedSlots _ e t)).variation)
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

set_option backward.isDefEq.respectTransparency false in
/-- Finite variation of the common occupied block follows from finite
variation of each incoming measure and boundedness on the restored cell. -/
theorem nativeUVC3PinnedInputShellBlock_finiteVariation
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (lo hi : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    ∀ V : NativeUVC3PinnedBlockInputs b F Q,
    (∀ β i, IsFiniteMeasure (V β i).variation) →
    IsFiniteMeasure (nativeUVC3PinnedInputShellBlock L hL M lo hi S layout u α V).variation := by
  classical
  intro b ι Q F V hV
  unfold nativeUVC3PinnedInputShellBlock
  dsimp only
  split
  · have hsmul (s : ℝ) (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ)
        (hμ : IsFiniteMeasure μ.variation) : IsFiniteMeasure (s • μ).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    refine hsmul _ _ (finiteVariation_sum Finset.univ _ fun β _ =>
      finiteVariation_sum Finset.univ _ fun κ _ => ?_)
    split
    · split
      · exact placement_finiteVariation L hL M lo hi β κ _ _ _ u (V β) (hV β)
      · rw [VectorMeasure.variation_zero]
        infer_instance
    · rw [VectorMeasure.variation_zero]
      infer_instance
  · rw [VectorMeasure.variation_zero]
    infer_instance

/-- A bounded test of the common shell increment is the finite sum of the
normalized wrapped tests of its occupied block differences. -/
theorem nativeUVC3PinnedInputShellIncrement_wrappedPair_eq_sum
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M h : ℕ) (K : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let block (l : ℤ) (S : A) :=
      let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
      let ι := (Fintype.equivFin S.val).symm
      nativeUVC3PinnedInputShellBlock L hL (M+1) l (h+1 : ℕ) S.val layout u α
        (fun β i => K (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (χ ∘ layout.sourceLabels (ι i)) (β i))
    let outer := referenceUV_wrappedCoefficientReanchor L₀ j
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, F x ∂[mul; outer (nativeUVC3PinnedInputShellIncrement (r := r) L hL M h K χ u α j)]) =
      ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ *
        (∫ᵛ x, F x ∂[mul; outer (wrap (block h S - block (h+1 : ℕ) S))]) := by
  classical
  intro A block outer wrap mul
  have he := nativeUVC3PinnedInputShellIncrement_eq_blockDifferences (r := r) L hL M h K χ u α j
  dsimp only at he
  rw [he]
  let Δ (S : A) := block h S - block (h+1 : ℕ) S
  change (∫ᵛ x, F x ∂[mul; outer (∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ • wrap (Δ S))]) = _
  have hc : (((L^2)⁻¹ : ℝ) : ℂ) = ((L : ℂ)^2)⁻¹ := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  have hsmul (W : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
      ((L : ℂ)^2)⁻¹ • W = ((L^2)⁻¹ : ℝ) • W := by
    rw [← hc]
    ext s hs
    simp only [smul_apply, smul_eq_mul, Complex.real_smul]
  simp only [outer, map_sum, referenceUV_wrappedCoefficientReanchor_smul]
  have hfin (S : A) (l : ℤ) : IsFiniteMeasure (block l S).variation :=
    nativeUVC3PinnedInputShellBlock_finiteVariation L hL (M+1) l (h+1 : ℕ)
      S.val _ u α _ (fun β i => hK _ _ _ _ _)
  have hΔ (S : A) : IsFiniteMeasure (Δ S).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hwrap (S : A) : IsFiniteMeasure (wrap (Δ S)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j (Δ S))
  have htest (S : A) : IsFiniteMeasure (outer (wrap (Δ S))).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L₀ j (wrap (Δ S)))
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun S _ => ?_)]
  · simp only [hsmul, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, hc, Δ]
  · rw [hsmul]
    have : IsFiniteMeasure (((L^2)⁻¹ : ℝ) • outer (wrap (Δ S))).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    exact Integrable.of_bound hF.aestronglyMeasurable B (Eventually.of_forall hB)

end TiltedIsing.Impl.Reference
