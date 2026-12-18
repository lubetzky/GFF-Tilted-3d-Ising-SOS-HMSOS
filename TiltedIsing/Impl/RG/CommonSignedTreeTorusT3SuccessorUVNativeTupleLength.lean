-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTupleBound
import Mathlib.Tactic

/-! # Length reserve on the original regular native lower histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3.UVNativeTupleHistory

open Classical Grassmann Lozenge Weak51
open scoped ENNReal

variable {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
  {P : Fin (k+1) → TorusFirstTreesInput T J}

/-- Each selected native line uses the shortest representative of the displacement
between its two original quotient labels, in mode coordinates. -/
@[expose] noncomputable def selectedDisplacement (h : UVNativeTupleHistory P)
    (i : Fin h.2.1.val.toList.length) : Pt :=
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
  let role := firstTreeChoiceRole (fun t => (label t).2 != 0) h.1.val
  let b := firstTreeRoleBlackSlot role h.1.property (jetKernelOneStepHistoryBlackEmbedding h.2.2.val i)
  let w := firstTreeRoleWhiteSlot role h.1.property (jetKernelOneStepHistoryWhiteEmbedding h.2.2.val i)
  let site j := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label j).1).out
  let d := site b - site w
  d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val

/-- Total selected length of this native lower BBF history. -/
@[expose] noncomputable def selectedLength (h : UVNativeTupleHistory P) : ℝ :=
  ∑ i, momentumNorm ((h.selectedDisplacement i).1, (h.selectedDisplacement i).2)

/-- Total lower length on the regular torus side. The internal trees use the
registered lifts of the original primitives. The relative translation chosen
for a selected edge does not enter these internal lengths. -/
@[expose] noncomputable def regularLength {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hT : T ∈ D.tori) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T)
    (h : UVNativeTupleHistory (fun i => (.inl (q i).val : TorusFirstTreesInput T J))) : ℝ :=
  (∑ i, vacuumInputConnectingLength (.inl (D.planarLift T hT (q i).val (q i).property))) +
    h.selectedLength

private theorem exp_selectedLength_le_reserve (h : UVNativeTupleHistory P)
    {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Real.exp (c * Real.sqrt (s * h.selectedLength)) ≤ h.selectedReserve (c * Real.sqrt s) := by
  let d (i : Fin h.2.1.val.toList.length) :=
    momentumNorm ((h.selectedDisplacement i).1, (h.selectedDisplacement i).2)
  change Real.exp (c * Real.sqrt (s * ∑ i, d i)) ≤
    ∏ i, firstIntegrationSpatialWeight (c * Real.sqrt s) (h.selectedDisplacement i)
  have hd (i) : 0 ≤ s * d i := mul_nonneg hs (momentumNorm_nonneg _)
  have hsum := vacuumPlanar_sqrt_sum_le Finset.univ (fun i => s * d i) hd
  rw [← Finset.mul_sum] at hsum
  have he (i) : firstIntegrationSpatialWeight (c * Real.sqrt s) (h.selectedDisplacement i) =
      Real.exp (c * Real.sqrt (s * d i)) := by
    simp only [firstIntegrationSpatialWeight, d, Real.sqrt_mul hs, mul_assoc]
  simp_rw [he]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hc)

/-- The spatial reserve for the full regular lower history is paid by the
primitive size reserves and the actual selected-line weights in the pinned
native tuple estimate. This holds before either upper contraction or any
choice of finite windows. -/
theorem regularLength_weight_le_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (hT : T ∈ D.tori)
    (q : Fin (k+1) → TorusFirstTreesSmallPattern D T)
    (h : UVNativeTupleHistory (fun i => (.inl (q i).val : TorusFirstTreesInput T J)))
    {s sMax c η : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c) (hη : 0 < η) :
    Real.exp (c * Real.sqrt (s * h.regularLength D hT q)) ≤
      (∏ i, Real.exp (c^2 * sMax / (2*η)) * Real.exp (η * (rgTorusPatternSize (q i).val : ℝ))) *
        h.selectedReserve (c * Real.sqrt s) := by
  let lift (i : Fin (k+1)) : TorusFirstTreesPlanarInput :=
    .inl (D.planarLift T hT (q i).val (q i).property)
  let l i := vacuumInputConnectingLength (lift i)
  have hl i : 0 ≤ l i := vacuumInputConnectingLength_nonneg _
  have hline : 0 ≤ h.selectedLength :=
    Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
  have hsum := vacuumPlanar_sqrt_sum_le Finset.univ (fun i => s * l i) (fun i => mul_nonneg hs (hl i))
  rw [← Finset.mul_sum] at hsum
  have hroot : Real.sqrt (s * h.regularLength D hT q) ≤
      (∑ i, Real.sqrt (s * l i)) + Real.sqrt (s * h.selectedLength) := by
    change Real.sqrt (s * ((∑ i, l i) + h.selectedLength)) ≤ _
    rw [mul_add]
    refine (vacuumPlanar_sqrt_add_le (mul_nonneg hs (Finset.sum_nonneg fun i _ => hl i))
      (mul_nonneg hs hline)).trans ?_
    exact add_le_add_left hsum _
  have hcost i : Real.exp (c * Real.sqrt (s * l i)) ≤
      Real.exp (c^2 * sMax / (2*η)) * Real.exp (η * (rgTorusPatternSize (q i).val : ℝ)) := by
    have hsize : (lift i).edges.card = rgTorusPatternSize (q i).val := by
      dsimp only [lift, TorusFirstTreesPlanarInput.edges]
      rw [rgPlanarPatternEdges_card, ← D.planarLift_size T hT (q i).val (q i).property]
    simpa only [l, hsize] using vacuumInputConnectingLength_exp_le_of_sizeReserve
      (lift i) hs hMax hc hη
  have hcosts : 0 ≤ ∏ i : Fin (k+1), Real.exp (c^2 * sMax / (2*η)) *
      Real.exp (η * (rgTorusPatternSize (q i).val : ℝ)) := by positivity
  calc
    _ ≤ (∏ i, Real.exp (c * Real.sqrt (s * l i))) *
        Real.exp (c * Real.sqrt (s * h.selectedLength)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hroot hc)
    _ ≤ _ := mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun i _ => hcost i))
      (exp_selectedLength_le_reserve h hs hc) (Real.exp_nonneg _) hcosts

end TiltedIsing.Impl.RG.Packet3.UVNativeTupleHistory
