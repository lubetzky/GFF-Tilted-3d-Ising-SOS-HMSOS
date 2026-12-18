-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryColumnOwner
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstIncidence
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood
import TiltedIsing.Impl.Interface.IsolatedInnerReference
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Intermediate reference preservation around retained lift-first inner defects

§3.2.1 [`sec:sos-histories`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- Along an inner sorting fiber, all outer changed cubes belong to
one actual outer state, whose new dot is carried by that state. -/
private theorem cylOuterPatch_innerColumn_creator
    (σ τ : Cube → Bool) (a b : Square → ℤ)
    (hσ : AxisHeightGraph 1 σ a) (hτ : AxisHeightGraph 1 τ b)
    (F : Finset (CylAxisDefect P 0 τ)) (hF : CylAxisDefectFamilySeparated F)
    (hpatch : σ = combineCylAxisDefectFamily P 0 τ F hF)
    (v : Square) (hne : a v ≠ b v) :
    ∃ d ∈ F,
      (∀ k, σ (axisColumnCube 1 v k) ≠ τ (axisColumnCube 1 v k) →
        axisPlanePoint 0 (axisColumnCube 1 v k) ∈ cylAxisSupportLift P 0 d.support) ∧
      axisColumnDot 1 v (a v) ∈ cylAxisDefectAddedFaces d := by
  obtain ⟨d, hd, hall⟩ := cyl_separated_family_interval_one_member F hF
    (fun k => axisPlanePoint 0 (axisColumnCube 1 v k))
    (min (a v) (b v)) (max (a v) (b v)) (by omega) (by
      intro k
      simp [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord,
        axisPlanePoint, SqStarAdj, Prod.ext_iff]) (by
      intro k hk hk'
      apply cyl_patch_changed_spin_support F hF
      rw [← hpatch]
      exact (axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v k).mpr ⟨hk, hk'⟩)
  have hchange (k : ℤ) (hk : σ (axisColumnCube 1 v k) ≠ τ (axisColumnCube 1 v k)) :
      axisPlanePoint 0 (axisColumnCube 1 v k) ∈ cylAxisSupportLift P 0 d.support := by
    obtain ⟨hk, hk'⟩ := (axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v k).mp hk
    exact hall k hk hk'
  have htouch : axisPlanePoint 0 (axisColumnDot 1 v (a v)).1.1 ∈ cylAxisSupportLift P 0 d.support ∨
      axisPlanePoint 0 ((axisColumnDot 1 v (a v)).1.1 +
        TiltedIsing.unitVec (axisColumnDot 1 v (a v)).1.2) ∈ cylAxisSupportLift P 0 d.support := by
    by_cases hlt : a v < b v
    · apply Or.inr
      have hc := hchange (a v) ((axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v _).mpr
        (by omega))
      simpa [axisColumnDot, ← axisColumnCube_succ] using hc
    · exact Or.inl (hchange (a v - 1)
        ((axisHeightGraph_spin_ne_iff 1 σ τ a b hσ hτ v _).mpr (by omega)))
  refine ⟨d, hd, hchange, ?_, fun h => hne ((axisColumnDot_mem_iff 1 τ b hτ v _).mp h)⟩
  apply (combineCylAxisDefectFamily_face_congr F hF d hd _ htouch).mp
  rw [← hpatch]
  exact (axisColumnDot_mem 1 σ a hσ Set.univ v (Set.mem_univ v)).1

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "φₛ" => auxiliaryReference S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects

/-- An outer state changing a cube on a retained inner neighborhood
belongs to the same actual lower overlap component as the inner state.
The argument uses the new intermediate dot and its carried footprint. -/
private theorem cylLiftFirstHistoryOuter_innerNeighborhood_same_component
    (g : CylHistoryInnerDefect H)
    (a : CylHistoryOuterDefect H) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 g.val.support))
    (ha : a.val.configuration c ≠ φₛ c) :
    (cylLiftFirstHistoryOverlapGraph H).connectedComponentMk (Sum.inl a) =
      (cylLiftFirstHistoryOverlapGraph H).connectedComponentMk (Sum.inr g) := by
  let top := fun v => charge (axisDefectSupport.axisFiber 1 (H).intermediate v)
  let ref := fun v => charge (axisDefectSupport.axisFiber 1 φₛ v)
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 := by
    intro hzero
    have hempty := (auxiliaryHistory_inactiveDefects X).2 hzero
    exact Finset.notMem_empty g.val (hempty ▸ g.property)
  have hg := axisHeightGraph_of_antitone 1 (H).intermediate
    (antitoneIn1_of_hmsosSurface (H).intermediateHmsos) (X.innerStep.2 hactive).2.1
  have hr := axisHeightGraph_of_antitone 1 φₛ (auxiliaryReference_isMonotone S).2.1
    (auxiliaryReference_hasFiberEnds S 1 hactive)
  have hchange : (H).intermediate c ≠ φₛ c := by
    rw [(H).intermediateIsPatch]
    exact cyl_patch_changed_spin_of_member (H).outerDefects (H).outerSeparated a.val a.property c ha
  have he : axisColumnCube 1 (axisPlanePoint 1 c) (cubeCoord c 1) = c := rfl
  have hn : top (axisPlanePoint 1 c) ≠ ref (axisPlanePoint 1 c) := by
    intro ht
    apply hchange
    rw [← he, hg, hr]
    change decide (cubeCoord c 1 < top (axisPlanePoint 1 c)) =
      decide (cubeCoord c 1 < ref (axisPlanePoint 1 c))
    rw [ht]
  obtain ⟨d, hd, hall, hdot⟩ := cylOuterPatch_innerColumn_creator (H).intermediate φₛ top ref hg hr
    (H).outerDefects (H).outerSeparated (H).intermediateIsPatch (axisPlanePoint 1 c) hn
  have hdc := hall (cubeCoord c 1) (he ▸ hchange)
  have hac := a.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne 0 _ _ c ha
  have hda : d = a.val := by
    by_contra hne
    exact (H).outerSeparated d hd a.val a.property hne _ hdc _ hac (Or.inl rfl)
  subst d
  have hactive₀ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := by
    intro hzero
    exact hchange (congrFun (X.outerStep.1 hzero) c)
  let h := fun v => charge (axisDefectSupport.axisFiber 0 φₛ v)
  have hgraph := axisHeightGraph_of_antitone 0 φₛ (auxiliaryReference_isMonotone S).1
    (auxiliaryReference_hasFiberEnds S 0 hactive₀)
  let z := axisPlanePoint 0 c
  let q := axisColumnDot 0 z (h z)
  have hz : z ∈ nbhd2 (cylLiftedSupportComponent Pₛ 0 a.val.support z) :=
    mem_nbhd2_of_sqStarDist_le (a := z) ⟨hac, .refl⟩ (by simp [sqStarDist_eq_supDist])
  have hq : q ∈ cylLiftFirstHistoryOuterFootprint H a :=
    Set.mem_iUnion₂.mpr ⟨z, hac, axisColumnDot_mem 0 φₛ h hgraph _ z hz⟩
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  refine ⟨Sum.inl_ne_inr, q, hq, ?_⟩
  have hinner : axisColumnDot 1 (axisPlanePoint 1 c) (top (axisPlanePoint 1 c)) ∈
      cylLiftFirstHistoryInnerFootprint H g := by
    apply (cylLiftFirst_dot_mem_iff Pₛ 1 (H).intermediate g.val.support _ true).mpr
    exact axisColumnDot_mem 1 (H).intermediate top hg _ _ hc
  exact Set.mem_iUnion₂.mpr ⟨_, hinner, Or.inr ⟨a, hdot, hq⟩⟩

/-- Whole-base-group restriction preserves the intermediate surface on
every neighborhood column of a retained inner state, without assuming
any independent-deletion or energy conclusion. -/
theorem auxiliaryLiftFirstRestrictedIntermediate_innerNeighborhood_eq
    (keep : (cylLiftFirstInterfaceBaseOverlapGraph H F).ConnectedComponent → Prop)
    (g : CylHistoryInnerDefect H)
    (hkeep : keep ((cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk
      (cylLiftFirstInterfaceLowerBaseObject H F (Sum.inr g)))) :
    ∀ c : Cube, axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 g.val.support) →
      cylLiftFirstInterfaceRestrictedIntermediate H F keep c = (H).intermediate c := by
  intro c hc
  rw [(H).intermediateIsPatch]
  apply combineCylAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.filter_subset _ _
  · intro a ha hchange
    refine Finset.mem_filter.mpr ⟨ha, ha, ?_⟩
    have he := cylLiftFirstHistoryOuter_innerNeighborhood_same_component X g ⟨a, ha⟩ c hc hchange
    change keep ((cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk
      (Sum.inl ((cylLiftFirstHistoryOverlapGraph H).connectedComponentMk (Sum.inl ⟨a, ha⟩))))
    rw [he]
    exact hkeep

end
end TiltedIsing.Impl.Interface
