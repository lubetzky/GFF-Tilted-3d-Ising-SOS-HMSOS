-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalPatternReach
import TiltedIsing.Impl.RG.DiracParityShellMoments

/-! # Original source and emitter positions in the bare planar tree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped NNReal

/-- The original source incidence pins its lifted anchor in the
primitive support. Every received slot starts at an original emitted
vertex, so both kinds of position use the same bare path length. -/
theorem physicalFieldBarePlanar_sourceEmitterDiameter_le
    {T : RGTorusShape} {r m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin (r+1)) (u : VacuumPlanarTuple T e owner)
    (h : UVPlaneFastTupleHistory u.val.1) :
    let Γ := torusFirstStepModePeriodLattice T
    let src (j : Fin (m+1)) := torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T e u.val.2 j).1
    quotientTupleDiameter Γ (fun i => ((Sum.elim src h.emitterSite i : Pt) : Pt ⧸ Γ)) ≤
      2 * h.length := by
  intro Γ src
  let vertex : Fin (m+1) ⊕ Fin h.degree → HexVertex :=
    Sum.elim (fun j => blackVertex (vacuumLiftedSourceEdge T e u.val.2 j).1)
      (fun i => (h.emitter i).2)
  let atOwner : Fin (m+1) ⊕ Fin h.degree → Fin (r+1) :=
    Sum.elim owner (fun i => (h.emitter i).1)
  have hmem (i : Fin (m+1) ⊕ Fin h.degree) : vertex i ∈ (u.val.1 (atOwner i)).support := by
    cases i with
    | inl j =>
      apply (vacuumPlanar_bareWords_mem_iff_support u.val.1 (owner j) _).mp
      change _ ∈ ((u.val.1 (owner j)).edges.toList.flatMap fun e => [e.1, e.2])
      exact List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr (u.property.1 j), by
        simp [vertex, torusFirstStepSourceEdge]⟩
    | inr i => exact h.emitter_mem i
  let lift := Sum.elim src h.emitterSite
  have hLift (i : Fin (m+1) ⊕ Fin h.degree) : lift i = torusFirstStepModeCoordinates (vertex i).1 := by
    cases i <;> rfl
  refine (quotientTupleDiameter_le_lift Γ lift).trans ?_
  have hpair (i j : Fin (m+1) ⊕ Fin h.degree) :
      ‖rgIntegerDisplacement (lift i - lift j)‖ ≤ 2 * h.length := by
    rw [hLift, hLift]
    have hnorm (z : Pt) : ‖rgIntegerDisplacement z‖ ≤ firstIntegrationLatticeLength z := by
      simpa only [rgIntegerDisplacement, Prod.norm_def, firstIntegrationLatticeLength] using
        momentumProductNorm_le (rgIntegerDisplacement z)
    exact (hnorm _).trans (h.vertexSpan_le (atOwner i) (atOwner j) (hmem i) (hmem j))
  have hnonneg : 0 ≤ 2 * h.length := (norm_nonneg _).trans (hpair (.inl 0) (.inl 0))
  unfold planarTupleDiameter
  rw [← Real.coe_toNNReal _ hnonneg]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro ij _
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ hnonneg]
  exact hpair ij.1 ij.2

end TiltedIsing.Impl.RG.Packet3
