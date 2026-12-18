-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleSpan
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleOutgoingReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalFastAnchor
import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import Mathlib.Tactic

/-! # A pattern vertex far from the legs forces a long history (M2, geometric part)

For a bare-fast plane history `h` of a tuple `P` of planar inputs, every pair of support vertices
of the primitives of `P` is within `2 * h.length` (the internal connecting trees and the selected
lines, composed along a Wick spanning tree). Consequently every support vertex of every primitive
is within `2 * h.outgoingLength y` of every outgoing position `y i`. Hence a primitive with a
vertex outside the ball of radius `rho + 2 R` about the centre of the legs forces
`R < h.outgoingLength y`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory

open Classical Grassmann Lozenge

variable {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}

private theorem supportDiam_le_length' (p : TorusFirstTreesPlanarInput) :
    finsetDiam torusFirstStepHexNorm (p.support.image fun a => torusFirstStepModeCoordinates a.1) ≤
      vacuumInputConnectingLength p := by
  unfold finsetDiam
  split_ifs with H
  · apply Finset.sup'_le
    intro u hu
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp (Finset.mem_product.mp hu).1
    obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp (Finset.mem_product.mp hu).2
    rw [← hea, ← heb, ← map_sub, torusFirstStepHexNorm_modeCoordinates]
    have h := vacuumInputConnectingLength_dist_le p ⟨a,ha⟩ ⟨b,hb⟩
    rw [vacuumTree_distance_eq] at h
    exact h
  · exact vacuumInputConnectingLength_nonneg p

/-- Any two support vertices of the primitives of a plane history are within twice the history
length. This is `emitterSite_span_le` for arbitrary support vertices instead of emitters. -/
theorem vertexSpan_le (h : UVPlaneFastTupleHistory P) (v v' : Fin (r+1))
    {a b : HexVertex} (ha : a ∈ (P v).support) (hb : b ∈ (P v').support) :
    firstIntegrationLatticeLength
      (torusFirstStepModeCoordinates a.1 - torusFirstStepModeCoordinates b.1) ≤ 2 * h.length := by
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h.1.property)
  let S := h.2.1.val
  let hist := h.2.2.val
  let bl (l : Fin S.toList.length) :=
    firstTreeRoleBlackSlot role h.1.property (jetKernelOneStepHistoryBlackEmbedding hist l)
  let wl (l : Fin S.toList.length) :=
    firstTreeRoleWhiteSlot role h.1.property (jetKernelOneStepHistoryWhiteEmbedding hist l)
  let owner := (firstTreeInputWordFamily words).owner
  let site k := torusFirstStepModeCoordinates (label k).1
  let A (v : Fin (r+1)) := (P v).support.image fun a => torusFirstStepModeCoordinates a.1
  have hs (k : Fin (Fintype.card (FirstTreeInputSlot words))) : site k ∈ A (owner k) :=
    Finset.mem_image.mpr ⟨label k,
      (vacuumPlanar_bareWords_mem_iff_support P _ _).mp (List.get_mem _ _), rfl⟩
  have hc : ContractionHistoryCompatible S.toList f.blackVertex f.whiteVertex hist :=
    (Finset.mem_filter.mp h.2.2.property).2
  have he (l : Fin S.toList.length) :
      s(owner (bl l), owner (wl l)) = s((S.toList.get l).1.1, (S.toList.get l).1.2) :=
    contractionHistoryCompatible_get S.toList f.blackVertex f.whiteVertex hist hc l
  have hma : torusFirstStepModeCoordinates a.1 ∈ A v :=
    Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hmb : torusFirstStepModeCoordinates b.1 ∈ A v' :=
    Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hp := wickSpanningTree_setPathBound torusFirstStepHexNorm torusFirstStepHexNorm_nonneg
    torusFirstStepHexNorm_add_le torusFirstStepHexNorm_neg S h.2.1.property
    (fun l => owner (bl l)) (fun l => owner (wl l)) he A (fun _ => 0)
    (fun l => ⟨⟨site (bl l), hs (bl l)⟩, ⟨site (wl l), hs (wl l)⟩⟩)
    v v' hma hmb
  simp only [add_zero, sub_zero] at hp
  have hlines :
      (∑ l : Fin S.toList.length, finsetPairDist torusFirstStepHexNorm
        (A (owner (bl l))) (A (owner (wl l))) 0) ≤ h.selectedLength := by
    let D : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℝ := fun a j =>
      torusFirstStepHexNorm (site (firstTreeRoleBlackSlot role h.1.property a) -
        site (firstTreeRoleWhiteSlot role h.1.property j))
    change _ ≤ vacuumPlanarContractionLength D hist
    rw [vacuumPlanarContractionLength_eq_sum_slots]
    apply Finset.sum_le_sum
    intro l _
    simpa only [add_zero] using finsetPairDist_le torusFirstStepHexNorm (0 : Pt)
      (hs (bl l)) (hs (wl l))
  have hsize : (∑ v, finsetDiam torusFirstStepHexNorm (A v)) ≤
      ∑ v, vacuumInputConnectingLength (P v) :=
    Finset.sum_le_sum fun v _ => supportDiam_le_length' (P v)
  change torusFirstStepHexNorm (torusFirstStepModeCoordinates a.1 - torusFirstStepModeCoordinates b.1) ≤
    2 * ((∑ v, vacuumInputConnectingLength (P v)) + h.selectedLength)
  exact hp.trans (mul_le_mul_of_nonneg_left
    ((add_le_add hlines hsize).trans_eq (add_comm _ _)) (by norm_num))

private theorem lengthNorm_outgoingDisplacement (h : UVPlaneFastTupleHistory P)
    (y : Fin h.degree → Pt) (i : Fin h.degree) :
    firstIntegrationLatticeLength (h.outgoingDisplacement y i) =
      firstIntegrationLatticeLength (y i - h.emitterSite i) := by
  unfold outgoingDisplacement uvPlaneEmissionDisplacement
  split
  · rfl
  · rw [← neg_sub (y i) (h.emitterSite i)]
    exact torusFirstStepHexNorm_neg _

/-- Every support vertex of every primitive is within twice the outgoing length of every outgoing
position. -/
theorem vertex_dist_le_outgoingLength (h : UVPlaneFastTupleHistory P) (y : Fin h.degree → Pt)
    (i : Fin h.degree) (v : Fin (r+1)) {a : HexVertex} (ha : a ∈ (P v).support) :
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - y i) ≤
      2 * h.outgoingLength y := by
  have h1 : firstIntegrationLatticeLength
      (torusFirstStepModeCoordinates a.1 - h.emitterSite i) ≤ 2 * h.length :=
    h.vertexSpan_le v (h.emitter i).1 ha (h.emitter_mem i)
  have h2 : firstIntegrationLatticeLength (h.emitterSite i - y i) =
      firstIntegrationLatticeLength (h.outgoingDisplacement y i) := by
    rw [lengthNorm_outgoingDisplacement, firstIntegrationLatticeLength_sub_comm]
  have h3 := firstIntegrationLatticeLength_add_le
    (torusFirstStepModeCoordinates a.1 - h.emitterSite i) (h.emitterSite i - y i)
  have h4 : torusFirstStepModeCoordinates a.1 - h.emitterSite i + (h.emitterSite i - y i) =
      torusFirstStepModeCoordinates a.1 - y i := by abel
  rw [h4] at h3
  have h5 : firstIntegrationLatticeLength (h.outgoingDisplacement y i) ≤
      ∑ j, firstIntegrationLatticeLength (h.outgoingDisplacement y j) :=
    Finset.single_le_sum (f := fun j => firstIntegrationLatticeLength (h.outgoingDisplacement y j))
      (fun _ _ => firstIntegrationLatticeLength_nonneg _) (Finset.mem_univ i)
  have h6 : firstIntegrationLatticeLength (h.emitterSite i - y i) ≥ 0 :=
    firstIntegrationLatticeLength_nonneg _
  unfold outgoingLength
  linarith

/-- **Geometric lemma.** If every outgoing position lies within `rho` of the centre `c` and
some primitive has a support vertex farther than `rho + 2 R` from `c`, then the outgoing length of
the history exceeds `R`. The history must have an outgoing slot. -/
theorem lt_outgoingLength_of_far (h : UVPlaneFastTupleHistory P) (y : Fin h.degree → Pt)
    (hdeg : 0 < h.degree) {c : Pt} {rho R : ℝ}
    (hy : ∀ i, firstIntegrationLatticeLength (y i - c) ≤ rho)
    {v : Fin (r+1)} {a : HexVertex} (ha : a ∈ (P v).support)
    (hfar : rho + 2 * R < firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - c)) :
    R < h.outgoingLength y := by
  let i : Fin h.degree := ⟨0, hdeg⟩
  have h1 := h.vertex_dist_le_outgoingLength y i v ha
  have h2 := firstIntegrationLatticeLength_add_le
    (torusFirstStepModeCoordinates a.1 - y i) (y i - c)
  have h3 : torusFirstStepModeCoordinates a.1 - y i + (y i - c) =
      torusFirstStepModeCoordinates a.1 - c := by abel
  rw [h3] at h2
  have h4 := hy i
  linarith

end TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory
