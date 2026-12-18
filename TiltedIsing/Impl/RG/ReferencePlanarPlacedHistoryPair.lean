-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredHistoryPair
public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistorySlots
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # BBF pairing of the actual placed shell contraction -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem wrappedWeightedPair {X : Type*} [MeasurableSpace X] {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (keep : X → (Fin f ⊕ Fin q) → ℝ × ℝ) (hk : Measurable keep)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : ∀ z, ‖F z‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let ν := (μ.withDensity D B).map keep
    (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ν]) =
      ∫ᵛ x, (referenceUV_liftSign (referenceUV_wrapImages L j (keep x)) *
        F (referenceUV_wrapReanchor L j (keep x))) * D x ∂[B; μ] := by
  classical
  intro B ν
  let G (x : (Fin f ⊕ Fin q) → ℝ × ℝ) := referenceUV_liftSign (referenceUV_wrapImages L j x) *
    F (referenceUV_wrapReanchor L j x)
  have hG : Measurable G := ((measurable_of_countable referenceUV_liftSign).comp
    (referenceUV_wrapImages_measurable L j)).mul (hF.comp (referenceUV_wrapReanchor_measurable L j))
  have hGb (x : (Fin f ⊕ Fin q) → ℝ × ℝ) : ‖G x‖ ≤ K := by
    have hs : ‖referenceUV_liftSign (referenceUV_wrapImages L j x)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages L j x))
    dsimp only [G]
    rw [norm_mul, hs, one_mul]
    exact hK _
  have : IsFiniteMeasure ν.variation := by
    have := referenceUV_withComplexDensity_finiteVariation μ D hD
    dsimp only [ν]
    infer_instance
  have hs : (referenceUV_positiveWrap L j).piecewise
        (F ∘ referenceUV_wrapReanchor L j) (-(F ∘ referenceUV_wrapReanchor L j)) = G := by
    funext x
    rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages L j x) with h | h
    · exact (Set.piecewise_eq_of_mem _ _ _ (show x ∈ referenceUV_positiveWrap L j from h)).trans
        (by simp [G, h])
    · have hx : x ∉ referenceUV_positiveWrap L j := by
        intro hx
        change referenceUV_liftSign (referenceUV_wrapImages L j x) = 1 at hx
        rw [h] at hx
        norm_num at hx
      exact (Set.piecewise_eq_of_notMem _ _ _ hx).trans (by simp [G, h])
  change _ = ∫ᵛ x, G (keep x) * D x ∂[B; μ]
  rw [referenceUV_wrappedCoefficientReanchor_complexPair L j ν F hF K hK, hs]
  exact referenceUV_pair_weightedPushforward μ D hD keep hk G hG K hGb

set_option backward.isDefEq.respectTransparency false in
/-- A balanced actual placed cumulant tested on the output chart splits
into pinned BBF history pairings. A single common Haar area remains
before the normalization of the shell increment. -/
theorem referencePlanar_placedShell_pair_eq_area_mul_pinnedHistories
    {r d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (N : ℕ)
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
    let D (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL h (h + (N : ℤ)) M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let B := ContinuousLinearMap.mul ℝ ℂ
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
    let ν := (τ.withDensity D B).map keep
    let T := ReferenceUVSquareTorus L
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    ∃ p : Fin n ≃ Fin f, let p' := p.sumCongr (Equiv.refl (Fin q))
      (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ν]) =
        (L : ℂ)^2 * ∑ S ∈ wickSpanningTrees, ∑ H ∈
          compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ∫ᵛ x, (∫ z, referencePlanar_torusHistoryTest a E' u S H L hL M h N χ ψ
            f' q' pick t (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i k => x i k + Z z i)
            ∂Measure.pi (fun _ : I => (volume : Measure T))) ∂[B; referenceUV_coefficientProduct μ] := by
  classical
  intro role m n σ pick a b w χ ψ E' D W keep B τ ν T I Z
  obtain ⟨p, hp⟩ := referencePlanar_placedHistory_externalOrder β κ hc e
  let p' := p.sumCongr (Equiv.refl (Fin q))
  refine ⟨p, ?_⟩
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
      (referenceUV_torusPlacedCumulant_continuous L hL M h _ β κ E ((monomialBasis d).coord u))
  change (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ν]) = _
  rw [wrappedWeightedPair L j τ D hD keep (referenceUV_torusRetainedSlots_measurable _ e t) F hF K hK]
  let G (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    referencePlanar_torusHistoryTest a E' u S H L hL M h N χ ψ f' q' pick t (p'.symm j) F'
  let histories (S : Finset (ForestPair (Fin (r+1)))) :=
    compatibleContractionHistories S.toList a.blackVertex a.whiteVertex
  have hsum (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
      (referenceUV_liftSign (referenceUV_wrapImages L j (keep x)) *
        F (referenceUV_wrapReanchor L j (keep x))) * D x =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ histories S, G S H x := by
    have hDx : D x = gaussianMarkedTreeCoefficient a id id E'
        (referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
          (fun i => x (b i).1 (.inl (b i).2)) (fun i => x (w i).1 (.inl (w i).2))) u :=
      referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced L hL M h N β κ E heven hc x u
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
    obtain ⟨hG, C, hC⟩ := referencePlanar_torusHistoryTest_measurable_bounded a E' u S H
      L hL M h N χ ψ f' q' pick t (p'.symm j) F' hS hL₁ hF' K hK'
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
  exact referencePlanar_restoredHistory_pair_eq_area_mul_pinned a E' u S H L hL M h N χ ψ
    f' q' pick t (p'.symm j) F' hS hL₁ (fun _ => rfl)
    (referencePlanar_placedHistory_external_even β κ hc heven)
    (firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven i))
    hF' K hK' root j₀ μ hμ

end TiltedIsing.Impl.RG
