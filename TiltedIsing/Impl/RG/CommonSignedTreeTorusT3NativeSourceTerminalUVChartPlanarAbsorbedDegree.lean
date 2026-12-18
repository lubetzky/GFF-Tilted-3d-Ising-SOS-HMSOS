-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleDegreeReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarPatchMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareSupport

/-! # All receiving degrees with the actual absorbed plane residual -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- The absorbed planar residual is summed on all balanced bare choices
at the receiving degree radius. The selected matrix carries its own line
weight, and the absorbed patch Gram price is paid once per owner. -/
theorem physicalFieldBarePlanar_absorbedTupleDegreeMass_le
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (selected : Pt → ℂ) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let fast := physicalVacuumNativeLatticeRow F z O j
    let trees := ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine selected)
        (P (firstTreeLabelledParent S j)).support (P j.succ).support
    (∑' h : UVPlaneFastTupleHistory P, h.mass fast selected t) *
      ENNReal.ofReal (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖) ≤
      ENNReal.ofReal (Real.exp ((t * Real.exp 1) *
        Fintype.card (FirstTreeInputSlot (vacuumBarePlanarWords P)))) *
        (ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) * trees) := by
  intro patch fast trees
  let word := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel word
  let colour l := !(label l).2
  let det := ∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖
  let cost := ∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B
  rw [UVPlaneFastTupleHistory.tsum_mass]
  unfold uvPlaneTupleFastHistoryMass
  rw [Finset.sum_mul]
  let degree (c : TorusFirstStepBBFChoice colour) :=
    firstTreeRoleCount (firstTreeChoiceRole colour c.val) .external
  let weighted (c : TorusFirstStepBBFChoice colour) :=
    let role := firstTreeChoiceRole colour c.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role c.property)
    let x i := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role c.property i)).1
    let y j := torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role c.property j)).1
    let K : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => selected (x i-y j)
    let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (x i-y j)
    (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
        ‖contractionCovarianceProduct K h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C‖)
  change (∑ c : TorusFirstStepBBFChoice colour, (ENNReal.ofReal (t ^ degree c) *
    ENNReal.ofReal (weighted c)) * ENNReal.ofReal det) ≤ _
  calc
    _ = ∑ c : TorusFirstStepBBFChoice colour, ENNReal.ofReal (t ^ degree c) *
        (ENNReal.ofReal (weighted c) * ENNReal.ofReal det) :=
      Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ _ := ?_
  refine uvPlaneChoice_massRadius_le_of_degreeBound colour
    (fun c => ENNReal.ofReal (weighted c) * ENNReal.ofReal det) _ ht ?_
  intro c
  let role := firstTreeChoiceRole colour c.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role c.property)
  let x i := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role c.property i)).1
  let y i := torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role c.property i)).1
  let K : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => selected (x i-y j)
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (x i-y j)
  let base := firstTreeEndpointSum f.blackVertex f.whiteVertex K
  have hw : 0 ≤ weighted c :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcost : 0 ≤ cost := Finset.prod_nonneg fun _ _ => by
    unfold vacuumPlanarPatchGramCost
    positivity
  have hbase : 0 ≤ base := firstTreeEndpointSum_nonneg _ _ _
  have hreal : weighted c * det ≤ base * (cost * Real.exp ((degree c : ℝ) + 2*r)) := by
    change (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
        ‖contractionCovarianceProduct K h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C‖) *
          det ≤ _
    dsimp only [base, firstTreeEndpointSum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun S hS => ?_
    calc
      _ ≤ ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
          ‖contractionCovarianceProduct K h‖ * (cost * Real.exp ((degree c : ℝ) + 2*r)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hr := physicalFieldBarePlanar_residual_mul_patchDet_le_of_localMass F z O j D hD u W B hGram
          L M fat P m hm hlocal hmass
          (⟨c, ⟨S,hS⟩, ⟨h,hh⟩, fun _ => (0 : Fin (2*1))⟩ : PhysicalFieldBarePlanarHistory P 1)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = _ * (cost * Real.exp ((degree c : ℝ) + 2*r)) := by rw [firstTreeHistoryNormSum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le S.toList _ _ K)
        (mul_nonneg hcost (Real.exp_nonneg _))
  rw [← ENNReal.ofReal_mul hw]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  have htree := physicalFieldBarePlanar_choiceEndpointSum_le_supportProducts P L M fat c selected
  change ENNReal.ofReal (base * Real.exp (2*r)) ≤ trees at htree
  calc
    _ = ENNReal.ofReal (Real.exp (degree c : ℝ)) *
        (ENNReal.ofReal cost * ENNReal.ofReal (base * Real.exp (2*r))) := by
      rw [Real.exp_add, ← ENNReal.ofReal_mul hcost, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl htree)

end TiltedIsing.Impl.RG.Packet3
