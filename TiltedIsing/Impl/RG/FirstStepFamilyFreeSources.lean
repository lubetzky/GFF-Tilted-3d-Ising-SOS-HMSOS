-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedInputs
public import TiltedIsing.Impl.RG.FirstSourcesRootedMargin
public import TiltedIsing.Impl.RG.FirstTreesPaddedThin
public import TiltedIsing.Impl.RG.FirstStepFamilyActivities
import Mathlib.Tactic

/-! # Paying the Gram and slow convolution costs of pure sources

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The small free source coefficient pays two ordinary
occurrences, including their padded integrated and external choices.
The resulting anchored bound is uniform in the finite source set.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Fixed cutoff cost of a free source vertex. Both actual slow-kernel
norms and the ordinary Gram bounds are retained. No temperature or
source-set parameter enters this constant. -/
noncomputable def firstStepFamilySourceFreeCost (D : FirstStepFamilyData ι C) (member : ι)
    (c Cg u : ℝ) : ℝ :=
  (firstStepFamilyWhiteCost D member c + max 1 (Real.sqrt (1+u^2))) *
    (firstStepFamilyOrdinaryBlackCost D member c + max 1 (Cg/u))

theorem firstStepFamilySourceFreeCost_nonneg (D : FirstStepFamilyData ι C) (member : ι)
    (c Cg u : ℝ) (hc : 0 ≤ c) :
    0 ≤ firstStepFamilySourceFreeCost D member c Cg u := by
  have hw := firstStepFamilyWhiteCost_nonneg D member c hc
  have hb : 0 ≤ firstStepFamilyOrdinaryBlackCost D member c := by
    unfold firstStepFamilyOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg C.scale)
  unfold firstStepFamilySourceFreeCost
  positivity

/-- The actual selected-matrix envelope at a pure source is its
ordinary two-occurrence cost. This identifies the cost used in the
mixed Gaussian tree comparison, rather than just the raw coefficient.
-/
theorem firstStepFamilySourceFreePatch_envelope_le
    (D : FirstStepFamilyData ι C) (member : ι) (c Cg u : ℝ)
    (hc : 0 ≤ c) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (e : FirstSourceEdge) (z : ℂ) :
    firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e) c z W B ≤
      ‖z‖ * firstStepFamilySourceFreeCost D member c Cg u := by
  have hwhite := firstStepFamilyWhiteCost_nonneg D member c hc
  have hblack : 0 ≤ firstStepFamilyOrdinaryBlackCost D member c := by
    unfold firstStepFamilyOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg C.scale)
  have hform (i : Fin 1) : firstNodePatchForm (firstSourceFreePatch e) D.weights i =
      .ordinary (selectedPatchFourierCoord (-e.1)) := by
    simp [firstNodePatchForm,SelectedPatchSupport.IsWhiteInterior,
      SelectedPatchSupport.IsInterior,SelectedPatchSupport.dual,firstSourceFreePatch,
      firstBalanceBlackCentre]
  have hcost (i : Fin 1) : firstStepFamilyBlackCost D member (firstSourceFreePatch e) c i = firstStepFamilyOrdinaryBlackCost D member c := by
    unfold firstStepFamilyBlackCost firstStepFamilyOrdinaryBlackCost
    rw [show firstStepFamilyBlackKernel (firstSourceFreePatch e) D.weights (D.externalKernel member) i =
      D.externalKernel member from
        funext (firstStepFamilyBlackKernel_complement (firstSourceFreePatch e)
          D.weights (D.externalKernel member) i (by rfl))]
  rw [firstStepFamilyPaddedPatchEnvelope,firstSourceFreePatch_matrix,Matrix.det_one,div_one,
    firstTreePaddedChoiceEnvelope,firstNodeOccurrenceEnvelope,
    firstNodeChoiceSum_eq,firstNodeChoiceSum_eq]
  simp only [Fin.prod_univ_one,hcost,hform]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  unfold firstStepFamilySourceFreeCost
  apply mul_le_mul
  · exact add_le_add_right (max_le_max_left 1
      (hgram.2.1 (selectedPatchFourierCoord (-honeycombNeighborCoord e.1 e.2)))) _
  · exact add_le_add_right (max_le_max_left 1
      (hgram.2.2 (.ordinary (selectedPatchFourierCoord (-e.1))))) _
  · positivity
  · positivity

/-- Physical, finite anchored sum after paying the actual Gram and
external costs. The reflection in Fourier coordinates is retained in
the root; it changes no incidence count. -/
theorem firstStepFamilySourceFreePaid_anchored_bound
    (D : FirstStepFamilyData ι C) (member : ι) (c Cg u v ρ : ℝ)
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (root : HexVertex) :
    (∑ e ∈ J, if root ∈ firstTreePatchSupport (firstSourceFreePatch e) then
      firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e) c
        (firstSourceFreeCoefficient D.weights twist A e) W B * Real.exp (2*v) else 0) ≤
      (6*Real.exp (2*v)*firstStepFamilySourceFreeCost D member c Cg u)*ρ := by
  let K := firstStepFamilySourceFreeCost D member c Cg u
  have hK : 0 ≤ K := firstStepFamilySourceFreeCost_nonneg D member c Cg u hc
  have hmem (e : FirstSourceEdge) :
      root ∈ firstTreePatchSupport (firstSourceFreePatch e) ↔
      firstTreePatchVertexEquiv.symm root ∈ firstSourceFreeSupport e := by
    rw [firstSourceFreePatch_support]
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      simpa using hx
    · intro hx
      exact Finset.mem_image.mpr ⟨_,hx,firstTreePatchVertexEquiv.apply_symm_apply root⟩
  calc
    _ ≤ ∑ e ∈ J, if firstTreePatchVertexEquiv.symm root ∈ firstSourceFreeSupport e then
        (‖firstSourceFreeCoefficient D.weights twist A e‖ * K) * Real.exp (2*v) else 0 := by
      apply Finset.sum_le_sum
      intro e he
      by_cases hh : root ∈ firstTreePatchSupport (firstSourceFreePatch e)
      · simp only [if_pos hh,if_pos ((hmem e).mp hh)]
        exact mul_le_mul_of_nonneg_right
          (firstStepFamilySourceFreePatch_envelope_le D member c Cg u hc W B hgram e _)
          (Real.exp_pos _).le
      · simp only [if_neg hh,if_neg (mt (hmem e).mpr hh),le_refl]
    _ = K * (∑ e ∈ J, if firstTreePatchVertexEquiv.symm root ∈ firstSourceFreeSupport e then
        ‖firstSourceFreeCoefficient D.weights twist A e‖ *
          Real.exp (v*(firstSourceFreeSupport e).card) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [firstSourceFreeSupport_card]
      split_ifs <;> ring
    _ ≤ K * (6*Real.exp (2*v)*ρ) := mul_le_mul_of_nonneg_left
      (firstSourceFree_anchored_bound D.weights twist htwist J A ρ v hρ hρ₁ hA _) hK
    _ = _ := by ring

end TiltedIsing.Impl.RG
