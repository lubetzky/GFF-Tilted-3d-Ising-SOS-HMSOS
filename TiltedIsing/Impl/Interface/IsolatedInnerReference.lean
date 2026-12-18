-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.GraphSurfacePaths
public import TiltedIsing.Impl.Interface.ComponentRestrictedPatch

/-! # Reference transport at retained inner defects

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]. An outer change on an inner
neighborhood sorting column creates the intermediate dot of that
column. Carrying this dot joins the outer and inner defects. Hence
whole-component restriction preserves the intermediate reference on
the entire neighborhood of every retained inner state.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Graph disagreement is the integer interval between the two tops in
any sorting direction. -/
theorem axisHeightGraph_spin_ne_iff (j : Fin 3) (σ τ : Cube → Bool)
    (a b : Square → ℤ) (hσ : AxisHeightGraph j σ a) (hτ : AxisHeightGraph j τ b)
    (v : Square) (k : ℤ) :
    σ (axisColumnCube j v k) ≠ τ (axisColumnCube j v k) ↔
      min (a v) (b v) ≤ k ∧ k < max (a v) (b v) := by
  rw [hσ v k, hτ v k]
  by_cases ha : k < a v <;> by_cases hb : k < b v <;> simp [ha, hb] <;> omega

/-- A graph dot occurs in another graph precisely when their tops agree. -/
theorem axisColumnDot_mem_iff (j : Fin 3) (τ : Cube → Bool)
    (b : Square → ℤ) (hτ : AxisHeightGraph j τ b) (v : Square) (m : ℤ) :
    axisColumnDot j v m ∈ orientedReferenceFaces τ ↔ m = b v := by
  have he : axisColumnCube j v (m - 1) + TiltedIsing.unitVec j =
      axisColumnCube j v m := by rw [← axisColumnCube_succ]; congr 1; omega
  change (τ (axisColumnCube j v (m - 1)) ≠
    τ (axisColumnCube j v (m - 1) + TiltedIsing.unitVec j) ∧
    τ (axisColumnCube j v (m - 1)) = true) ↔ _
  rw [he, hτ v _, hτ v _]
  by_cases ha : m - 1 < b v <;> by_cases hb : m < b v <;> simp [ha, hb] <;> omega

/-- Along an inner sorting fiber, all outer changed cubes belong to
one actual outer state, whose new dot is carried by that state. -/
theorem outerPatch_innerColumn_creator
    (σ τ : Cube → Bool) (a b : Square → ℤ)
    (hσ : AxisHeightGraph 1 σ a) (hτ : AxisHeightGraph 1 τ b)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ)) (hF : AxisDefectFamilySeparated F)
    (hpatch : σ = combineAxisDefectFamily n Θ₁ Θ₂ 0 τ F hF)
    (v : Square) (hne : a v ≠ b v) :
    ∃ d ∈ F,
      (∀ k, σ (axisColumnCube 1 v k) ≠ τ (axisColumnCube 1 v k) →
        axisPlanePoint 0 (axisColumnCube 1 v k) ∈ axisSupportLift 0 d.support) ∧
      axisColumnDot 1 v (a v) ∈ axisDefectAddedFaces d := by
  obtain ⟨d, hd, hall⟩ := separated_family_interval_one_member F hF
    (fun k => axisPlanePoint 0 (axisColumnCube 1 v k))
    (min (a v) (b v)) (max (a v) (b v)) (by omega) (by
      intro k
      simp [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord,
        axisPlanePoint, SqStarAdj, Prod.ext_iff]) (by
      intro k hk hk'
      apply patch_changed_spin_support F hF
      rw [← hpatch]
      exact (axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v k).mpr ⟨hk, hk'⟩)
  have hchange (k : ℤ) (hk : σ (axisColumnCube 1 v k) ≠ τ (axisColumnCube 1 v k)) :
      axisPlanePoint 0 (axisColumnCube 1 v k) ∈ axisSupportLift 0 d.support := by
    obtain ⟨hk, hk'⟩ := (axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v k).mp hk
    exact hall k hk hk'
  have htouch : axisPlanePoint 0 (axisColumnDot 1 v (a v)).1.1 ∈ axisSupportLift 0 d.support ∨
      axisPlanePoint 0 ((axisColumnDot 1 v (a v)).1.1 +
        TiltedIsing.unitVec (axisColumnDot 1 v (a v)).1.2) ∈ axisSupportLift 0 d.support := by
    by_cases hlt : a v < b v
    · apply Or.inr
      have hc := hchange (a v) ((axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v _).mpr
        (by omega))
      simpa [axisColumnDot, ← axisColumnCube_succ] using hc
    · exact Or.inl (hchange (a v - 1)
        ((axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v _).mpr (by omega)))
  refine ⟨d, hd, hchange, ?_, fun h => hne ((axisColumnDot_mem_iff 1 τ b hτ v _).mp h)⟩
  apply (combineAxisDefectFamily_face_congr F hF d hd _ htouch).mp
  rw [← hpatch]
  exact (axisColumnDot_mem 1 σ a hσ Set.univ v (Set.mem_univ v)).1

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- An outer state changing a cube on a retained inner neighborhood
belongs to the same actual lower overlap component as the inner state.
The argument uses the new intermediate dot and its carried footprint. -/
theorem historyOuter_innerNeighborhood_same_component
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (g : HistoryInnerDefect h)
    (a : HistoryOuterDefect h) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support))
    (ha : a.val.configuration c ≠ φ.1 c) :
    (historyOverlapGraph h).connectedComponentMk (Sum.inl a) =
      (historyOverlapGraph h).connectedComponentMk (Sum.inr g) := by
  let top := fun v => charge (axisDefectSupport.axisFiber 1 h.intermediate v)
  let ref := fun v => charge (axisDefectSupport.axisFiber 1 φ.1 v)
  have hg := axisHeightGraph_of_antitone 1 h.intermediate
    (historyIntermediate_antitone_inner h)
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ h.intermediatePeriodic.choose
      h.intermediate h.intermediatePeriodic.choose_spec 1)
  have hr := axisHeightGraph_of_antitone 1 φ.1 hφ.2.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1 φ.property.choose_spec 1)
  have hchange : h.intermediate c ≠ φ.1 c := by
    rw [h.intermediateIsPatch]
    exact patch_changed_spin_of_member h.outerDefects h.outerSeparated a.val a.property c ha
  have he : axisColumnCube 1 (axisPlanePoint 1 c) (cubeCoord c 1) = c := rfl
  have hn : top (axisPlanePoint 1 c) ≠ ref (axisPlanePoint 1 c) := by
    intro ht
    apply hchange
    rw [← he, hg, hr]
    change decide (cubeCoord c 1 < top (axisPlanePoint 1 c)) =
      decide (cubeCoord c 1 < ref (axisPlanePoint 1 c))
    rw [ht]
  obtain ⟨d, hd, hall, hdot⟩ := outerPatch_innerColumn_creator h.intermediate φ.1 top ref hg hr
    h.outerDefects h.outerSeparated h.intermediateIsPatch (axisPlanePoint 1 c) hn
  have hdc := hall (cubeCoord c 1) (he ▸ hchange)
  have hac := a.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne 0 _ _ c ha
  have hda : d = a.val := by
    by_contra hne
    exact h.outerSeparated d hd a.val a.property hne _ hdc _ hac (Or.inl rfl)
  subst d
  obtain ⟨q, hq⟩ := historyOuterFootprint_nonempty h a
  apply history_same_component_of_common_face h (Sum.inl a) (Sum.inr g) q hq
  exact Set.mem_iUnion₂.mpr ⟨axisColumnDot 1 (axisPlanePoint 1 c) (top (axisPlanePoint 1 c)),
    axisColumnDot_mem 1 h.intermediate top hg _ _ hc, Or.inr ⟨a, hdot, hq⟩⟩

/-- Whole-base-group restriction preserves the intermediate surface on
every neighborhood column of a retained inner state, without assuming
any independent-deletion or energy conclusion. -/
theorem interfaceRestrictedIntermediate_innerNeighborhood_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (keep : (interfaceBaseOverlapGraph h F).ConnectedComponent → Prop)
    (g : HistoryInnerDefect h)
    (hkeep : keep ((interfaceBaseOverlapGraph h F).connectedComponentMk
      (interfaceLowerBaseObject h F (Sum.inr g)))) :
    ∀ c : Cube, axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
      interfaceRestrictedIntermediate h F keep c = h.intermediate c := by
  intro c hc
  rw [h.intermediateIsPatch]
  apply combineAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.filter_subset _ _
  · intro a ha hchange
    refine Finset.mem_filter.mpr ⟨ha, ha, ?_⟩
    have he := historyOuter_innerNeighborhood_same_component h g ⟨a, ha⟩ c hc hchange
    change keep ((interfaceBaseOverlapGraph h F).connectedComponentMk
      (Sum.inl ((historyOverlapGraph h).connectedComponentMk (Sum.inl ⟨a, ha⟩))))
    rw [he]
    exact hkeep

end
end TiltedIsing.Impl.Interface
