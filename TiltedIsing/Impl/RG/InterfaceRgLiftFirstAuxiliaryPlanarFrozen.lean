-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRawMasks
import TiltedIsing.Impl.Interface.IsolatedInnerReference
import TiltedIsing.Impl.Interface.InterfacePlanarEmptyHistory
import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness
import TiltedIsing.Impl.Sos.PlanarHistoryFootprints

/-! # Frozen vertical sectors have no planar geometric blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem noHorizontalReferenceFace_on_sheet {W : Set HexVertex}
    {φ ρ : Cube → Bool} (agree : ∀ c, MeetsW W c → φ c = ρ c)
    (frozen : Function.Periodic ρ (TiltedIsing.unitVec 2))
    (f : OrientedReferenceFace) (hf : f ∈ orientedReferenceFaces φ) (hi : f.1.2 = 2)
    (hW : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) : False := by
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
  obtain ⟨k, hk⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
  obtain ⟨l, hl⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
  have e₁ := agree f.1.1 ⟨k, hk ▸ hW v hv⟩
  have e₂ := agree (f.1.1 + TiltedIsing.unitVec f.1.2) ⟨l, hl ▸ hW v hv⟩
  apply hf.1
  change φ f.1.1 = φ (f.1.1 + TiltedIsing.unitVec f.1.2)
  rw [e₁, e₂, hi, frozen]

private theorem frozenSheet_antitoneStage_eq {W : Set HexVertex} (φ : PlanarFootprintReference)
    (τ : SosFinitePlanarState φ.spin) (hτ : AntitoneIn 2 τ.val)
    (support : ∀ c, τ.val c ≠ φ.spin c → IsWCube W c)
    (noFace : ∀ f : OrientedReferenceFace, f ∈ orientedReferenceFaces φ.spin → f.1.2 = 2 →
      (∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) → False) :
    τ.val = φ.spin := by
  let H (z : Square) := charge (axisDefectSupport.axisFiber 2 φ.spin z)
  let K (z : Square) := charge (axisDefectSupport.axisFiber 2 τ.val z)
  have hH : AxisHeightGraph 2 φ.spin H := axisHeightGraph_of_antitone 2 φ.spin
    (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 2) (φ.ends 2)
  have hK : AxisHeightGraph 2 τ.val K := axisHeightGraph_of_antitone 2 τ.val hτ
    (planarHistory_state_ends τ 2 (φ.ends 2))
  funext c
  by_contra hc
  let z := axisPlanePoint 2 c
  let f := axisColumnDot 2 z (H z)
  have href : f ∈ orientedReferenceFaces φ.spin :=
    (axisColumnDot_mem_iff 2 φ.spin H hH z _).mpr rfl
  have hheight : H z ≠ K z := by
    intro he
    have hk := hK z c.2.2
    have hh := hH z c.2.2
    rw [he] at hh
    exact hc (hk.trans hh.symm)
  have hn : f ∉ orientedReferenceFaces τ.val :=
    fun h => hheight ((axisColumnDot_mem_iff 2 τ.val K hK z _).mp h)
  have hcover : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W := by
    by_cases e₁ : τ.val f.1.1 = φ.spin f.1.1
    · have e₂ : τ.val (f.1.1 + TiltedIsing.unitVec f.1.2) ≠
          φ.spin (f.1.1 + TiltedIsing.unitVec f.1.2) := by
        intro e₂
        exact hn ((orientedReferenceFaces_mem_congr τ.val φ.spin f e₁ e₂).mpr href)
      intro v hv
      obtain ⟨j, hj⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
      exact hj ▸ support _ e₂ j
    · intro v hv
      obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
      exact hj ▸ support _ e₁ j
  exact noFace f href rfl hcover

-- Statement (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On an embedded window of a vertically frozen sector the finite planar
-- history has three identity stages. A geometric defect would give an
-- actual horizontal reference face over the window.
theorem auxiliaryLiftFirst_planarHistory_identity_of_vertical_count_zero
    {S : InterfaceMatchingSector} (h₃ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root) :
    H.lower.intermediate.val = φ.spin ∧ H.lower.finalState.val = φ.spin ∧ H.interface.val = φ.spin := by
  have frozen : Function.Periodic (auxiliaryReference S) (TiltedIsing.unitVec 2) := by
    have h := matchingSurface_unit_period_of_count_zero S.n S.Θ₁ S.Θ₂ S.matching 2 h₃
    rw [← InterfaceMatchingSector.planeMatching_eq_positiveLift S] at h
    exact h
  have noFace := noHorizontalReferenceFace_on_sheet hφ frozen
  have sup := auxiliaryLiftFirst_planarHistory_changes_in_expanded H hW
  have hT := frozenSheet_antitoneStage_eq φ H.lower.intermediate H.lower.spinConstraints.2.2.2.1
    (fun c hc => sup c (Or.inl hc)) noFace
  have hF := frozenSheet_antitoneStage_eq φ H.lower.finalState H.lower.spinConstraints.2.2.2.2
    (fun c hc => sup c (Or.inr (Or.inl hc))) noFace
  refine ⟨hT, hF, ?_⟩
  funext c
  by_contra hc
  have hdiff : H.interface.val c ≠ H.lower.finalState.val c :=
    fun h => hc (h.trans (congrFun hF c))
  let z := axisPlanePoint 2 c
  let E := axisDefectSupport 2 H.interface.val H.lower.finalState.val
  have hz : z ∈ E := axisDefectSupport_of_spin_ne 2 _ _ c hdiff
  let a (x : Square) := charge (axisDefectSupport.axisFiber 2 φ.spin x)
  have graph : AxisHeightGraph 2 φ.spin a := axisHeightGraph_of_antitone 2 φ.spin
    (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 2) (φ.ends 2)
  let f := axisColumnDot 2 z (a z)
  have hf : f ∈ liftFirstComponentFaces 2 φ.spin E z := by
    apply axisColumnDot_mem 2 φ.spin a graph
    exact mem_nbhd2_of_sqStarDist_le (a := z) ⟨hz, .refl⟩ (by simp [sqStarDist_eq_supDist])
  have hraw := (auxiliaryLiftFirst_planarHistory_rawMasks_in_expanded H hW).2.2
  exact noFace f hf.1 rfl (hraw z hz f hf)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- There is no normalized planar geometric block supported on the lift
-- of a pattern in a vertically frozen matching.
theorem auxiliaryLiftFirst_planarNormalizedBlock_empty_of_vertical_count_zero
    {S : InterfaceMatchingSector} (h₃ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    {φ : PlanarFootprintReference}
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    IsEmpty {H : AuxiliaryLiftFirstPlanarNormalizedBlock φ //
      ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H.val C) ⊆
        P.liftComponent root} := by
  refine ⟨fun B => ?_⟩
  let H := B.val.val
  obtain ⟨hT, hF, hI⟩ := auxiliaryLiftFirst_planarHistory_identity_of_vertical_count_zero
    h₃ P root H hφ B.property
  have he : H = interfacePlanarEmptyHistory φ :=
    interfacePlanarHistory_eq_of_states H _
      (planarHistory_eq_of_states H.lower _ hT hF) hI
  have conn : (auxiliaryLiftFirstPlanarExpandedGraph H).Connected := B.val.property
  rw [he] at conn
  obtain ⟨C⟩ := conn.nonempty
  change (interfacePlanarEmptyHistory φ).overlapGraph.ConnectedComponent at C
  refine Quot.inductionOn C ?_
  intro vertex
  rcases vertex with lower | vertical
  · refine Quot.inductionOn lower ?_
    intro defect
    rcases defect with outer | inner
    · exact (Finset.notMem_empty _ outer.property).elim
    · exact (Finset.notMem_empty _ inner.property).elim
  · exact (Finset.notMem_empty _ vertical.property).elim

end
end TiltedIsing.Impl.RG
