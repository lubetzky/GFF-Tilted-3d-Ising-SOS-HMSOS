-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlanarImageSpan
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalPatternReach
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- Every omitted source image is in the planar long cutoff once the torus
is large relative to the finite set of prescribed anchors. The comparison
uses the original source incidence, so it covers every bare history. -/
theorem physicalFieldBarePlanar_nonzeroImage_mem_longCut
    (H : ℝ) (hH : 0 < H) (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
      {T : RGTorusShape} (hT : T ∈ D.tori), D.shapeConstant ≤ H → N₀ ≤ T.scale →
      ∀ {k m : ℕ} (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
        (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner)
        (h : UVPlaneFastTupleHistory u.val.1),
      u.val.2 ≠ 0 →
        (T.scale : ℝ) / (24 * H) ≤
          2 * (∑ v, ((u.val.1 v).edges.card : ℝ)) + h.selectedLength := by
  obtain ⟨N₀, hSpan⟩ := physicalT3_uvPlanarImage_span_ge_of_largeScale H hH E
  refine ⟨N₀, ?_⟩
  intro Ξ _ D T hT hShape hN k m e owner u h hImage
  let x (i : Fin (m+1)) := (vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.2 i).1
  have hmem (i : Fin (m+1)) : blackVertex (x i) ∈ (u.val.1 (owner i)).support := by
    apply (vacuumPlanar_bareWords_mem_iff_support u.val.1 (owner i) _).mp
    change _ ∈ ((u.val.1 (owner i)).edges.toList.flatMap fun e => [e.1, e.2])
    exact List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr (u.property.1 i), by
      simp [x, torusFirstStepSourceEdge]⟩
  obtain ⟨i, hi⟩ := hSpan hT hShape hN e u.val.2 hImage
  change vacuumTreeSystole T / 2 ≤ momentumNorm (rgIntegerDisplacement (x i - x 0)) at hi
  have hDist : firstIntegrationLatticeLength
      (torusFirstStepModeCoordinates (x i) - torusFirstStepModeCoordinates (x 0)) =
      momentumNorm (rgIntegerDisplacement (x i - x 0)) := by
    rw [← map_sub]
    exact torusFirstStepHexNorm_modeCoordinates _
  have hlen := h.vertexSpan_le (owner i) (owner 0) (hmem i) (hmem 0)
  change firstIntegrationLatticeLength
      (torusFirstStepModeCoordinates (x i) - torusFirstStepModeCoordinates (x 0)) ≤ 2 * h.length at hlen
  rw [hDist] at hlen
  have hlong := (vacuumTreeSystole_quarter_ge D hT hShape).trans
    (show vacuumTreeSystole T / 4 ≤ h.length by linarith only [hi, hlen])
  refine hlong.trans ?_
  change (∑ v, vacuumInputConnectingLength (u.val.1 v)) + h.selectedLength ≤ _
  rw [Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun v _ => vacuumInputConnectingLength_le_size (u.val.1 v)) le_rfl

end TiltedIsing.Impl.RG.Packet3
