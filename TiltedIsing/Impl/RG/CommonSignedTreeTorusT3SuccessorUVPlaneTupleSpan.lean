-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import Mathlib.Tactic

/-! # Spatial span of the emitted slots of a mixed plane UV history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory

open Classical Grassmann Lozenge

variable {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}

/-- A slot site in the mode coordinates used by the plane emission kernel. -/
@[expose] noncomputable def emitterSite (h : UVPlaneFastTupleHistory P) (i : Fin h.degree) : Pt :=
  torusFirstStepModeCoordinates (h.emitter i).2.1

private theorem supportDiam_le_length (p : TorusFirstTreesPlanarInput) :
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

/-- The distance between any two emitted source slots is bounded by twice
the original lower length. The selected lines use their compatible
contraction endpoints, including when the slots belong to different owners. -/
theorem emitterSite_span_le (h : UVPlaneFastTupleHistory P) (i j : Fin h.degree) :
    firstIntegrationLatticeLength (h.emitterSite i - h.emitterSite j) ≤ 2 * h.length := by
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h.1.property)
  let S := h.2.1.val
  let hist := h.2.2.val
  let b (l : Fin S.toList.length) :=
    firstTreeRoleBlackSlot role h.1.property (jetKernelOneStepHistoryBlackEmbedding hist l)
  let w (l : Fin S.toList.length) :=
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
      s(owner (b l), owner (w l)) = s((S.toList.get l).1.1, (S.toList.get l).1.2) :=
    contractionHistoryCompatible_get S.toList f.blackVertex f.whiteVertex hist hc l
  have hm (k : Fin h.degree) : h.emitterSite k ∈ A (h.emitter k).1 :=
    Finset.mem_image.mpr ⟨(h.emitter k).2, h.emitter_mem k, rfl⟩
  have hp := wickSpanningTree_setPathBound torusFirstStepHexNorm torusFirstStepHexNorm_nonneg
    torusFirstStepHexNorm_add_le torusFirstStepHexNorm_neg S h.2.1.property
    (fun l => owner (b l)) (fun l => owner (w l)) he A (fun _ => 0)
    (fun l => ⟨⟨site (b l), hs (b l)⟩, ⟨site (w l), hs (w l)⟩⟩)
    (h.emitter i).1 (h.emitter j).1 (hm i) (hm j)
  simp only [add_zero, sub_zero] at hp
  have hlines :
      (∑ l : Fin S.toList.length, finsetPairDist torusFirstStepHexNorm
        (A (owner (b l))) (A (owner (w l))) 0) ≤ h.selectedLength := by
    let D : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℝ := fun a j =>
      torusFirstStepHexNorm (site (firstTreeRoleBlackSlot role h.1.property a) -
        site (firstTreeRoleWhiteSlot role h.1.property j))
    change _ ≤ vacuumPlanarContractionLength D hist
    rw [vacuumPlanarContractionLength_eq_sum_slots]
    apply Finset.sum_le_sum
    intro l _
    simpa only [add_zero] using finsetPairDist_le torusFirstStepHexNorm (0 : Pt)
      (hs (b l)) (hs (w l))
  have hsize : (∑ v, finsetDiam torusFirstStepHexNorm (A v)) ≤
      ∑ v, vacuumInputConnectingLength (P v) :=
    Finset.sum_le_sum fun v _ => supportDiam_le_length (P v)
  change torusFirstStepHexNorm (h.emitterSite i - h.emitterSite j) ≤
    2 * ((∑ v, vacuumInputConnectingLength (P v)) + h.selectedLength)
  exact hp.trans (mul_le_mul_of_nonneg_left ((add_le_add hlines hsize).trans_eq (add_comm _ _)) (by norm_num))

end TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory
