-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLiftReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLiftReserve
import Mathlib.Tactic

/-! # The weight of the actual shortest torus lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal

/-- The torus spatial reserve on a regular tree factors into an endpoint
size charge and the shortest quotient displacements of the selected lines. -/
theorem VacuumRegularAllocatedHistory.treeReserve_exp_le_torusLineWeight
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    {s c : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hc : 0 ≤ c) :
    let i := a.outer
    let words := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel words
    let P := (vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint
    let q t := rgBerezinCoordinateIndex T (label t).1
    let d t v := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
    let w t v := firstIntegrationSpatialWeight (c * Real.sqrt s) (d t v +
      (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d t v)).val)
    Real.exp (c * a.treeReserve hT (a.shortestLift hT) s) ≤
      (∏ v, Real.exp (2*c * (P v).edges.card)) *
        vacuumCoordinateLineWeight (firstTreeInputWordFamily words) (fun l => (label l).2 != 0) w i.2 := by
  intro i words label P q d w
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  let x := vacuumRegularReferenceSlot a R
  have hx (t : Fin (Fintype.card (FirstTreeInputSlot words))) :
      (x t : HexCoord ⧸ rgPeriodLattice T.basis) = q t := by
    have h := ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
      i P R.embedded R.projects).choose_spec 0).1 t
    simpa only [x, vacuumRegularReferenceSlot, Pi.zero_apply, AddSubgroup.coe_zero, add_zero] using h.1
  have hline : vacuumCoordinateLineWeight (firstTreeInputWordFamily words)
      (fun l => (label l).2 != 0) w i.2 =
      ∏ l : a.Line, Real.exp (c * Real.sqrt (s * a.selectedLength hT (a.shortestLift hT) l)) := by
    unfold vacuumCoordinateLineWeight
    apply Finset.prod_congr rfl
    intro l _
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let h := i.2.2.2.1.val
    let b := firstTreeRoleBlackSlot role i.2.1.property (jetKernelOneStepHistoryBlackEmbedding h l)
    let v := firstTreeRoleWhiteSlot role i.2.1.property (jetKernelOneStepHistoryWhiteEmbedding h l)
    change w b v = _
    have he := vacuumTorusSelectedLineMass_eq_of_positions T (c * Real.sqrt s)
      (fun _ _ => 1) (x b) (x v) (label b).1 (label v).1 (hx b) (hx v)
    let d' := torusFirstStepModeCoordinates (x b) - torusFirstStepModeCoordinates (x v)
    let z := d' + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d').val
    have hw : w b v = firstIntegrationSpatialWeight (c * Real.sqrt s) z := by
      simpa only [vacuumTorusSelectedLineMass, norm_one, mul_one] using he
    rw [hw]
    exact spatialWeight_eq_selected_exp z hs (a.selectedLength_shortestLift_mode_eq hT l).symm
  rw [hline, VacuumRegularAllocatedHistory.treeReserve, mul_add, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro v _
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left (sqrt_internalLength_le_twiceSize (P v) hs₁) hc).trans_eq (by ring)

/-- A long torus cutoff pays the common spatial rate out of its own
weighted histories, on the original torus contraction. -/
theorem physicalVacuumTreeSplit_longTorus_allocated_mass_le_weightedRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (j : Fin 2)
    {s H c : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H) (hc : 0 ≤ c) :
    let A := VacuumRegularTorusAllocatedTuple D T word owner
    let I₀ := Σ p : A, VacuumTorusTupleHistory p.val
    let a (i : I₀) : VacuumRegularAllocatedHistory D T (k := k+1) word := ⟨owner,i.1,i.2⟩
    let I := {i : I₀ // vacuumTreeSystole T / 4 ≤ (a i).treeLength hT ((a i).shortestLift hT)}
    let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
      (.longTorus j (a i.val) i.property)
    let decay := Real.exp (-c * (Real.sqrt (1 / (24*H)) * Real.sqrt ((T.scale : ℝ)*s)))
    let mass (i : I₀) :=
      let P := (vacuumRegularLiftReference D T hT word owner i.1).endpoint
      let words := physicalTorusOuterWords i.1.val
      let label := firstTreeInputSlotLabel words
      let q t := rgBerezinCoordinateIndex T (label t).1
      let d t v := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
      let w t v := firstIntegrationSpatialWeight (c * Real.sqrt s) (d t v +
        (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d t v)).val)
      (∏ v, Real.exp (2*c * (P v).edges.card)) *
        vacuumCoordinateLineWeight (firstTreeInputWordFamily words) (fun l => (label l).2 != 0) w i.2 *
        ‖physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r word j (a i)‖
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal decay * ∑' i : I₀, ENNReal.ofReal (mass i) := by
  intro A I₀ a I row decay mass
  have h (i : I) : ENNReal.ofReal ‖row i‖ ≤ ENNReal.ofReal decay * ENNReal.ofReal (mass i.val) := by
    let b := a i.val
    let u := b.shortestLift hT
    let f := physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r word j b
    have hf : ‖row i‖ = ‖f‖ := by
      change ‖(if j = 1 then (1 : ℂ) else -1) * f‖ = ‖f‖
      by_cases hj : j = 1 <;> simp [hj]
    rw [hf, ← ENNReal.ofReal_mul (show 0 ≤ decay from Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hl := b.longTree_sqrt_le hT u hs hH i.property
    have hp : 1 ≤ decay * Real.exp (c * b.treeReserve hT u s) := by
      dsimp only [decay]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hl hc])
    calc
      _ ≤ (decay * Real.exp (c * b.treeReserve hT u s)) * ‖f‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hp
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact b.treeReserve_exp_le_torusLineWeight hT hs hs₁ hc
  rw [← ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum h).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun i : I₀ => ENNReal.ofReal decay * ENNReal.ofReal (mass i)))

end TiltedIsing.Impl.RG.Packet3

