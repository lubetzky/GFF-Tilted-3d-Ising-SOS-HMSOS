-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierNode
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryFlagCopy
import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncodingLower

/-! # Deletion of the other enlarged SOS histories preserves a physical column -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosSelectedColumnTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Retaining a complete enlarged component at the reference face
preserves both physical stage configurations on that column. The
statement applies even if the original column has no net change. -/
theorem sosSelectedEnlargedHistory_spins_eq_of_columnTile
    {n a b : ℕ+} {β : ℝ}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : SosEnlargedCoefficientScales n a b β) (h : twoStepHistory n a b φ hφ)
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) (z : Square)
    (hz : sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 z) ∈
      sosEnlargedComponentUnion B h A) :
    let h' := sosSelectedTwoStepHistory h (fun C => C ∈ A.supp)
    ∀ k : ℤ, h'.intermediate (z.1,z.2,k) = h.intermediate (z.1,z.2,k) ∧
      h'.finalSurface (z.1,z.2,k) = h.finalSurface (z.1,z.2,k) := by
  let keep : (historyOverlapGraph h).ConnectedComponent → Prop := fun C => C ∈ A.supp
  have hkeep (d : HistoryDefect h) (hd : historyDefectChangesColumn h z d) :
      keep ((historyOverlapGraph h).connectedComponentMk d) := by
    let C := (historyOverlapGraph h).connectedComponentMk d
    let D := (sosEnlargedOverlapGraph B h).connectedComponentMk C
    have ht : sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 z) ∈
        (sosStackCoverComponentPeriodicTiles h C : Set _) := by
      rw [sosSmallLocality_componentTiles_eq_faces]
      exact ⟨_, historyAssignedFootprint_subset_component h d
        (historyDefectChangesColumn_face_mem h z d hd), rfl⟩
    have hCD : C ∈ D.supp := (D.mem_supp_iff C).mpr rfl
    have hq := sosEnlargedComponentUnion_contains_base B h D C hCD ht
    have he : D = A := by
      by_contra hne
      exact Set.disjoint_left.mp (sosEnlargedComponentUnion_disjoint B h D A hne) hq hz
    change C ∈ A.supp
    rwa [← he]
  intro _ k
  let c : Cube := (z.1,z.2,k)
  have ho : ∀ d ∈ h.outerDefects, d.configuration c ≠ φ.1 c →
      d ∈ sosSelectedOuterSubfamily h keep := by
    intro d hd hc
    let x : HistoryOuterDefect h := ⟨d, hd⟩
    simp only [sosSelectedOuterSubfamily, Finset.mem_filter]
    exact ⟨hd, hd, hkeep (.inl x) ⟨k, hc⟩⟩
  constructor
  · change sosSelectedIntermediate h keep c = h.intermediate c
    rw [h.intermediateIsPatch]
    have hsub : sosSelectedOuterSubfamily h keep ⊆ h.outerDefects := by
      intro d hd
      simp only [sosSelectedOuterSubfamily, Finset.mem_filter] at hd
      exact hd.1
    exact combineAxisDefectSubfamily_eq_of_changesRetained h.outerDefects
      (sosSelectedOuterSubfamily h keep) h.outerSeparated
      (sosSelectedOuterSubfamily_separated h keep) hsub c ho
  · change (sosSelectedTwoStepHistory h keep).finalSurface c = h.finalSurface c
    rw [interfaceComponents_selectedHistoryFinal]
    exact (interfaceComponents_selectedFinal_eq_on_column h keep z hkeep k).symm

/-- Lift the actual enlarged component carrying a column into an
embedded planar chart. In that shared lift its normalized mark gives the
two flags of the full periodic history on every queried chart cube. -/
theorem sosPhysicalChartSelectedComponent_flags
    {n a b : ℕ+} {L U : Fin 3 → ℤ} {β : ℝ}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (B : SosEnlargedCoefficientScales n a b β) (h : twoStepHistory n a b φ hφ)
    (A : (sosEnlargedOverlapGraph B h).ConnectedComponent)
    (P : Finset (HexVertex × HexVertex)) (hP : (P : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hprojection : P.image (projectPeriodicTile n a b) = sosReconstructionPattern B h A)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ P},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (o : DiagonalPoint) (r : ℝ)
    (hb : ∀ e ∈ P, periodDistance true (triangleCenter e.1) o ≤ r ∧
      periodDistance true (triangleCenter e.2) o ≤ r)
    (hn : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (z : Square) (k : ℤ) (hc : (z.1,z.2,k) ∈ G.neighborWindow)
    (hz : sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 z) ∈
      sosEnlargedComponentUnion B h A) :
    let e := G.contributingEquiv φ hφ β B P hP hbox B.historyLength_gt_one B.radiusLower o r hb hn
    let h' := sosSelectedTwoStepHistory h (fun C => C ∈ A.supp)
    let d := e.symm ⟨h', hprojection.symm ▸ sosColumnCarrier_selectedEnlargedSummandIncluded B h A⟩
    let c : Cube := (z.1,z.2,k)
    ((sosPlanarHistoryCode P d.1).normalize (planarHistory_reference φ hφ)).stageFlags
        (planarHistory_reference φ hφ) c =
      (decide (h.intermediate c ≠ φ.1 c), decide (h.finalSurface c ≠ h.intermediate c)) := by
  intro e h' d c
  have hd := sosPlanarNormalizedHistoryCode_stageFlags_of_periodicCopy G φ hφ B P hP hbox
    o r hb hn d c hc
  change _ = (decide ((e d).1.intermediate c ≠ φ.1 c),
    decide ((e d).1.finalSurface c ≠ (e d).1.intermediate c)) at hd
  have he : (e d).1 = h' :=
    congrArg Subtype.val (e.apply_symm_apply
      ⟨h', hprojection.symm ▸ sosColumnCarrier_selectedEnlargedSummandIncluded B h A⟩)
  rw [he] at hd
  obtain ⟨hi, hf⟩ := sosSelectedEnlargedHistory_spins_eq_of_columnTile B h A z hz k
  change h'.intermediate c = h.intermediate c at hi
  change h'.finalSurface c = h.finalSurface c at hf
  rw [hi, hf] at hd
  exact hd

end
end TiltedIsing.Impl.Transfer
end
