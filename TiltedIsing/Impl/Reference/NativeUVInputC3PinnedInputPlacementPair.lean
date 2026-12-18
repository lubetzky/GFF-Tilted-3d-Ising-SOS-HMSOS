-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellRestoredHistoryPair
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryPair
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellResidualGram
import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison

/-! # The native occupied placement as a sum of rooted BBF histories -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- For a balanced placement the actual wrapped native coefficient pairs
with the sum of tested histories, with the free root Haar area explicit. -/
theorem nativeUVC3PinnedInputPlacement_pair_eq_area_mul_histories
    {r d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ)
    (f' q' : Fin (r+1) → ℕ)
    (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (hμ : ∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F) (K : ℝ) (hK : ∀ x, ‖F x‖ ≤ K)
    (root : Fin (r+1)) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let b (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
    let w (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
    let χ (i : Fin m) := (β (b i).1 (b i).2).1
    let ψ (i : Fin m) := (β (w i).1 (w i).2).1
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let B := ContinuousLinearMap.mul ℝ ℂ
    let ν := nativeUVC3PinnedInputPlacement L hL M (h-1) h β κ e t E u W
    let T := ReferenceUVSquareTorus L
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      let p' := p.sumCongr (Equiv.refl (Fin q))
      (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ν]) =
        (L : ℂ)^2 * ∑ S ∈ wickSpanningTrees, ∑ H ∈
          compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ∫ᵛ x, (∫ z, nativeUVC3ShellHistoryTest a E' u S H L hL M h χ ψ
            f' q' pick t (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i k => x i k + Z z i)
            ∂Measure.pi (fun _ : I => (volume : Measure T))) ∂[B; referenceUV_coefficientProduct μ] := by
  classical
  intro role m n σ pick a b w χ ψ E' W B ν T I Z
  let D (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL (h-1) h M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
  let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
  intro p hp p'
  let F' (y : (Fin n ⊕ Fin q) → ℝ × ℝ) := F (y ∘ p'.symm)
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hK' : ∀ y, ‖F' y‖ ≤ K := fun y => hK _
  have (i : Fin (r+1)) : IsFiniteMeasure (W i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (μ i))
  have (i : Fin (r+1)) : IsFiniteMeasure (referenceUV_restoreCoefficient L (W i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L (W i))
  have : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite _
  have hD : τ.Integrable D :=
    referenceUV_torusRestoreProduct_integrable L W D
      (placedCumulant_continuous L hL M (-nativeUVC3BandCovariance L hL (h-1) h M) β κ E ((monomialBasis d).coord u))
  change (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ((τ.withDensity D B).map keep)]) = _
  rw [wrappedWeightedPair L j τ D hD keep (referenceUV_torusRetainedSlots_measurable _ e t) F hF K hK]
  let G (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    nativeUVC3ShellHistoryTest a E' u S H L hL M h χ ψ f' q' pick t (p'.symm j) F'
  let histories (S : Finset (ForestPair (Fin (r+1)))) :=
    compatibleContractionHistories S.toList a.blackVertex a.whiteVertex
  have hsum (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
      (referenceUV_liftSign (referenceUV_wrapImages L j (keep x)) *
        F (referenceUV_wrapReanchor L j (keep x))) * D x =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ histories S, G S H x := by
    have hDx : D x = gaussianMarkedTreeCoefficient a id id E'
        (nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
          (fun i => x (b i).1 (.inl (b i).2)) (fun i => x (w i).1 (.inl (w i).2))) u :=
      nativeUVC3ShellPlacedCumulant_eq_markedTree_of_balanced L hL M h β κ E heven hc x u
    let out : (Fin n ⊕ Fin q) → ℝ × ℝ :=
      Sum.elim (fun i => x (pick (Fin.natAdd (m+m) i)).1 (.inl (pick (Fin.natAdd (m+m) i)).2))
        (fun i => x (t i).1 (.inr (t i).2))
    have hout : out = keep x ∘ p' := by
      funext i
      cases i with
      | inl i =>
        change x (pick (Fin.natAdd (m+m) i)).1 (.inl (pick (Fin.natAdd (m+m) i)).2) =
          x (e (p i)).1 (.inl (e (p i)).2.val)
        rw [hp i]
      | inr i => rfl
    have hs := referencePlanar_wrapTest_congr_fermions L p j (keep x) F
    change (referenceUV_liftSign (referenceUV_wrapImages L (p'.symm j) (keep x ∘ p')) *
      F' (referenceUV_wrapReanchor L (p'.symm j) (keep x ∘ p'))) = _ at hs
    rw [← hout] at hs
    rw [← hs, hDx]
    simp only [gaussianMarkedTreeCoefficient, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun H _ => rfl
  have hi S (hS : S ∈ wickSpanningTrees) (H : ContractionHistory m S.toList.length) :
      τ.Integrable (G S H) := by
    obtain ⟨hG, C, hC⟩ := nativeUVC3ShellHistoryTest_measurable_bounded a E' u S H
      L hL M h χ ψ f' q' pick t (p'.symm j) F' hS hF' K hK'
    exact Integrable.of_bound hG.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  simp_rw [hsum]
  rw [VectorMeasure.integral_finsetSum (f := fun S x => ∑ H ∈ histories S, G S H x)
    wickSpanningTrees (fun S hS => VectorMeasure.Integrable.fun_finsetSum _ (fun H _ => hi S hS H))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hi S hS H), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  exact nativeUVC3ShellRestoredHistory_pair_eq_area_mul_pinned a E' u S H L hL M h χ ψ
    f' q' pick t (p'.symm j) F' hS (fun _ => rfl)
    (referencePlanar_placedHistory_external_even β κ hc heven)
    (firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven i))
    hF' K hK' root j₀ μ hμ

end TiltedIsing.Impl.Reference
