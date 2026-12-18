-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredHistory
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # The centered history bound in the signed occurrence cumulant -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-- Transfer centered history bounds to the actual signed Gaussian cumulant.
The covariance moves leave the occurrence labels, Wick signs and extraction
monomial fixed. Each compatible history is charged once, with no factorial
from taking the norm (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_renormalizedVertexCumulant_centered_le_of_histories
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (phase : ℂ)
    (B : (S : Finset (ForestPair (Fin (s + 1)))) → ContractionHistory q S.toList.length → ℝ)
    (hB : ∀ S ∈ wickSpanningTrees (V := Fin (s + 1)),
      ∀ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        ‖phase * sourceShellHistoryValue S a.blackVertex a.whiteVertex h C -
          sourceShellHistoryValue S a.blackVertex a.whiteVertex h C'‖ ≤ B S h) :
    ‖phase * renormalizedVertexCumulant a C - renormalizedVertexCumulant a C'‖ ≤
      renormalizedExternalExtractionCost n *
        ∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
          ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, B S h := by
  classical
  rw [renormalizedVertexCumulant_eq_bbf a heven, renormalizedVertexCumulant_eq_bbf a heven]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  let e := (monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  let ε := a.wickSign * (contractionHistorySign h : ℂ)
  have he : ‖e‖ = renormalizedExternalExtractionCost n := rfl
  have hε : ‖ε‖ = 1 := by
    obtain ⟨σ, hσ⟩ := a.wickSign_is_unit_sign
    simp only [ε, norm_mul, hσ, firstTree_unitSign_norm, one_mul]
  have hchannel (D : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexBBFChannel a D S h =
        e * ε * sourceShellHistoryValue S a.blackVertex a.whiteVertex h D := by
    unfold renormalizedVertexBBFChannel sourceShellHistoryValue
    change ε * _ * _ * e = e * ε * (_ * _)
    ring
  rw [hchannel, hchannel, show
    phase * (e * ε * sourceShellHistoryValue S a.blackVertex a.whiteVertex h C) -
      e * ε * sourceShellHistoryValue S a.blackVertex a.whiteVertex h C' =
    e * ε * (phase * sourceShellHistoryValue S a.blackVertex a.whiteVertex h C -
      sourceShellHistoryValue S a.blackVertex a.whiteVertex h C') by ring,
    norm_mul, norm_mul, hε, mul_one, he]
  exact mul_le_mul_of_nonneg_left (hB S hS h hh) (he ▸ norm_nonneg e)

/-- The marked displacement estimate for the physical signed cumulant.
The contracted arrays are evaluated at the marked sites before and after
centering, with the relative phase for retained marked legs. -/
theorem norm_renormalizedVertexCumulant_centered_bilinear_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ t c₁ cΓ R : ℝ}
    (G : JetKernelTreeShellControl g κ t c₁ cΓ) (hG : G.HasDisplacementBound R)
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (b w : Fin q → JetLeg × (ℤ × ℤ)) (bi wi : Option (Fin q))
    (x : ℤ × ℤ) (phase : ℂ) (hR : 0 ≤ R) :
    let b' := sourceShellHistoryMoveSite b bi x
    let w' := sourceShellHistoryMoveSite w wi x
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (b i) (w j)
    let C' : Matrix (Fin q) (Fin q) ℂ := fun i j => g.value (b' i) (w' j)
    ‖phase * renormalizedVertexCumulant a C - renormalizedVertexCumulant a C'‖ ≤
      renormalizedExternalExtractionCost n *
        ∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
          ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            sourceShellHistoryCenteredBudget G b w h bi wi x phase R := by
  intro b' w' C C'
  apply norm_renormalizedVertexCumulant_centered_le_of_histories a heven
  intro S hS h _
  exact norm_sourceShellHistory_centered_bilinear_le G hG S a.blackVertex a.whiteVertex b w h
    (wickSpanningTrees_isTree hS).isAcyclic bi wi x phase hR

end TiltedIsing.Impl.RG
