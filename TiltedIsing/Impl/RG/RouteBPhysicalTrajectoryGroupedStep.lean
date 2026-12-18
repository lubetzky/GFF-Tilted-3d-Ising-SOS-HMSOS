-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryRowComparison
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryPreparedKinetic
import all TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves

/-! # The grouped Wick step

Under the smallness `‖nativeStepRatio D g j‖ ≤ 1/2` of the depth-`j` step ratio, the leaf
comparison at depth `j` of vertex-input tables passes to the grouped successors, prepared at depth
`j + 1`, at depth `j + 1`. The smallness is used (as in `routeB_fieldProfileJetRow_eq_of_leafComparison`)
to sum the retained and incoming jets inside the routed loop integral. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The ordered leaves of the grouped tables of one conserving ordering. -/
theorem routeB_leaf_eq_of_leafComparison
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (X B VX VB : SelectedPlaneWords) (hL : RouteBLeafComparison D j M X B)
    (hX : RouteBGroupedLeafTable D g j M X VX) (hB : RouteBGroupedLeafTable D g j M B VB)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : n ≤ M) (γ : Fin f → Bool × Bool)
    (col : Fin n → Fin 3) (κ : Fin f ⊕ Fin n → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (hBand : n = 0 → f = 2 → RouteBLeafBandAdmissible D (j+1) γ (fun i => κ (.inl i))) :
    routeBOrderedSeedLeaf D VX col γ κ =
      (-1 : ℂ)^n * routeBOrderedSeedLeaf D VB col (routeBFlipColours γ) κ :=
  routeB_leaf_eq_of_rowComparison D g j M hz X B VX VB hX hB hf he hn γ col κ hκ
    (fun s σ => routeB_row_eq_of_leafComparison D g j M hz X B hL hf hn γ col κ hκ hBand s σ)

/-- The exterior actions of the grouped tables. -/
theorem routeB_action_eq_of_leafComparison
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (X B VX VB : SelectedPlaneWords) (hL : RouteBLeafComparison D j M X B)
    (hX : RouteBGroupedLeafTable D g j M X VX) (hB : RouteBGroupedLeafTable D g j M B VB)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : n ≤ M) (α : Fin f → Bool × Bool)
    (col : Fin n → Fin 3) (μ : Slots f n → Plane) (hμ : ∑ a, μ a = 0)
    (hBand : n = 0 → f = 2 → RouteBLeafBandAdmissible D (j+1) α (fun i => μ (.inl i))) :
    receiverAction D VX col α μ =
      (-1 : ℂ)^n * receiverAction D VB col (routeBFlipColours α) μ := by
  classical
  rw [scalarSeed_action_eq_signedOrdered, scalarSeed_action_eq_signedOrdered, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hperm : ∑ a, (μ ∘ π.sumCongr (Equiv.refl (Fin n))) a = 0 :=
    (Equiv.sum_comp (π.sumCongr (Equiv.refl (Fin n))) μ).trans hμ
  have hband' : n = 0 → f = 2 → RouteBLeafBandAdmissible D (j+1) (α ∘ π)
      (fun i => (μ ∘ π.sumCongr (Equiv.refl (Fin n))) (.inl i)) := fun h0 h2 =>
    routeB_leafBandAdmissible_comp_equiv D (j+1) π α (fun i => μ (.inl i)) (hBand h0 h2)
  rw [routeB_leaf_eq_of_leafComparison D g j M hz X B VX VB hL hX hB hf he hn (α ∘ π) col _ hperm
    hband']
  have hfl : routeBFlipColours α ∘ π = routeBFlipColours (α ∘ π) := rfl
  rw [hfl]
  ring

/-- The grouped Wick step, under the smallness of the depth-`j` step ratio. -/
theorem routeBGroupedWickStep_of_smallRatio
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (X B VX VB : SelectedPlaneWords) :
    RouteBGroupedWickStep D g j M X B VX VB := by
  classical
  intro hL hX hB f n hfe hf2 hn co α μ hμ hBand
  let PX := prepared D g (j+1) VX
  let PB := prepared D g (j+1) VB
  have h1 := routeB_averagedSeedLeaf_eq_action D PX co α μ
  have hProjection : routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord PB β co)
      co α μ = (f.factorial : ℂ)⁻¹ * receiverAction D PB co (routeBFlipColours α) μ :=
    packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D PB co (fun i => (α i).1)
      (fun i => (α i).2) μ (fun _ => complexMeasure_isFiniteMeasure_variation _)
  have hAct := routeB_action_eq_of_leafComparison D g j M hz X B VX VB hL hX hB hf2 hfe hn α co μ hμ
    hBand
  have hKflip := receiverAction_kinetic_flip D g (j+1) co α μ hμ
  have hK : (-1 : ℂ)^n * receiverAction D (selectedP180KineticSubtraction D g (j+1)) co α μ =
      receiverAction D (selectedP180KineticSubtraction D g (j+1)) co α μ := by
    by_cases h0 : n = 0
    · subst h0
      simp
    · rw [receiverAction_kinetic_eq_zero D g (j+1) (fun h => h0 h.2)]
      simp
  change routeBOrderedSeedLeaf D (fun _ _ β co => routeB_projectedReceivingWord
    (fun f n β co => PX f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co) β co) co α μ = _
  rw [h1, hProjection, receiverAction_prepared, receiverAction_prepared]
  rw [hAct]
  have hKflip' : receiverAction D (selectedP180KineticSubtraction D g (j+1)) co
      (routeBFlipColours α) μ = receiverAction D (selectedP180KineticSubtraction D g (j+1)) co α μ :=
    hKflip
  rw [hKflip']
  linear_combination ((f.factorial : ℂ)⁻¹) * (-hK)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
