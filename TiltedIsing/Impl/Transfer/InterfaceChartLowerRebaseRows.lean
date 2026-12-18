-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryCopy
public import TiltedIsing.Impl.Transfer.InterfaceChartLowerRows
import TiltedIsing.Impl.Transfer.InterfaceChartSliceRebase
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierTests

/-! # Lower-cover row transport across the actual planar reference swap -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance chartLowerRebaseTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

private theorem localizedSlice_subset_patch
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (W : Finset Cube) (H : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W)
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.1.assignedFootprint d ⊆ P)
    {C : (planarHistory_localize φ W hφ H).overlapGraph.ConnectedComponent}
    (p : SosPlanarComponentSlice (planarHistory_localize φ W hφ H) C) :
    (planarHistory_componentSliceTiles _ W.finite_toSet p : Set (HexVertex × HexVertex)) ⊆
      SosLocalPlanarHistory.faceTile '' P := by
  let h := planarHistory_localize φ W hφ H
  have hp : ∀ d, (planarHistory_forget φ W hφ h).assignedFootprint d ⊆ P := by
    rw [show planarHistory_forget φ W hφ h = H.1 from planarHistory_forget_localize φ W hφ H]
    exact hP
  intro t ht
  have ht' := planarHistory_componentSliceTiles_subset h W.finite_toSet p ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht'
  have hq' := (h.componentFootprint_finite W.finite_toSet C).mem_toFinset.mp hq
  obtain ⟨d, -, hd⟩ := Set.mem_iUnion₂.mp hq'
  refine ⟨q, hp (planarHistory_forgetDefectEquiv φ W hφ h d) ?_, rfl⟩
  rw [planarHistory_forget_assignedFootprint]
  exact hd

/-- The copied lower covers of two confined planar references have the same
rows in both directions, matched by their unquotiented tile sets. This
preserves class and length at any common cutoff. -/
theorem interfaceCopyLower_rebase_rows_of_ball
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (H : SosConfinedPlanarHistory (planarHistory_reference φ hφ) ch.W)
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.1.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hconf : (H.1.rebase (planarHistory_reference ψ hψ) P hP hψP).modificationWindow ⊆ ch'.W) :
    let h := planarHistory_localize φ ch.W hφ H
    let h' := planarHistory_localize ψ ch'.W hψ ⟨H.1.rebase (planarHistory_reference ψ hψ) P hP hψP, hconf⟩
    ∀ (_G₀ : PlanarHistoryFootprintEmbedding n a b 0 (ch.W : Set Cube) h.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 φ.1))
    (_G₁ : PlanarHistoryFootprintEmbedding n a b 1 (ch.W : Set Cube) h.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h.intermediate.1))
    (_G₀' : PlanarHistoryFootprintEmbedding n' a' b' 0 (ch'.W : Set Cube) h'.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 ψ.1))
    (_G₁' : PlanarHistoryFootprintEmbedding n' a' b' 1 (ch'.W : Set Cube) h'.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h'.intermediate.1))
    (_hfaces : ∀ d, ∀ q ∈ h.innerFootprint d,
      q.1.1 ∈ ch.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch.T)
    (_hfaces' : ∀ d, ∀ q ∈ h'.innerFootprint d,
      q.1.1 ∈ ch'.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch'.T)
    (_hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) h.footprint)
    (_hinj' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) h'.footprint)
    (o : DiagonalPoint) (r : ℝ) (_hr : 0 ≤ r)
    (_hb : ∀ C, ∀ t ∈ h.componentTiles ch.W.finite_toSet C,
      periodDistance true (triangleCenter t.1) o ≤ r)
    (_hb' : ∀ C, ∀ t ∈ h'.componentTiles ch'.W.finite_toSet C,
      periodDistance true (triangleCenter t.1) o ≤ r)
    (_hn : 6 * r + 4 < (n : ℝ)) (_hn' : 6 * r + 4 < (n' : ℝ)),
    let A := sosSmallLocality_copyHistory φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
      ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
      (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
      (fun j => ch.transverse_inj (j.castAdd 1)) h
    let A' := sosSmallLocality_copyHistory ψ hψ (ch'.W : Set Cube) ch'.T ch'.W.finite_toSet
      ch'.sheet_subset ch'.inj ch'.neighbors (fun j => ch'.V (j.castAdd 1))
      (fun j => ch'.squares (j.castAdd 1)) (fun j => ch'.star (j.castAdd 1))
      (fun j => ch'.transverse_inj (j.castAdd 1)) h'
    ∃ e : (historyOverlapGraph A.1).ConnectedComponent ≃
        (historyOverlapGraph A'.1).ConnectedComponent,
      ∀ C,
        let matchRows := fun J J' : StraightRow => ∃ K : StraightRow,
          J.tiles.image (projectPeriodicTile n a b) = K.tiles.image (projectPeriodicTile n a b) ∧
          J'.tiles.image (projectPeriodicTile n' a' b') = K.tiles.image (projectPeriodicTile n' a' b') ∧
          J.length = J'.length ∧ rowClass J = rowClass J' ∧
          (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 ∧
          (K.tiles : Set _) ⊆ SosLocalPlanarHistory.faceTile '' P
        (∀ J, Sum.inr J ∈ lowerPieces A.1 C →
          ∃ J', Sum.inr J' ∈ lowerPieces A'.1 (e C) ∧ matchRows J J') ∧
        (∀ J', Sum.inr J' ∈ lowerPieces A'.1 (e C) →
          ∃ J, Sum.inr J ∈ lowerPieces A.1 C ∧ matchRows J J') := by
  dsimp only
  intro G₀ G₁ G₀' G₁' hfaces hfaces' hinj hinj' o r hr hb hb' hn hn'
  obtain ⟨g, hg⟩ := planarHistory_localized_rebase_componentSliceTiles φ hφ ψ hψ
    ch.W ch'.W H P hP hψP hconf
  let u := (planarHistory_copyHistory_graphIso_of_embedding φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
    (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
    (fun j => ch.transverse_inj (j.castAdd 1)) _ G₀ G₁ hfaces hinj).connectedComponentEquiv
  let v := (planarHistory_copyHistory_graphIso_of_embedding ψ hψ (ch'.W : Set Cube) ch'.T
    ch'.W.finite_toSet ch'.sheet_subset ch'.inj ch'.neighbors (fun j => ch'.V (j.castAdd 1))
    (fun j => ch'.squares (j.castAdd 1)) (fun j => ch'.star (j.castAdd 1))
    (fun j => ch'.transverse_inj (j.castAdd 1)) _ G₀' G₁' hfaces' hinj').connectedComponentEquiv
  refine ⟨(u.symm.trans g.connectedComponentEquiv).trans v, ?_⟩
  intro C
  obtain ⟨D, rfl⟩ := u.surjective C
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  constructor
  · intro J hJ
    obtain ⟨p, K, hK, hlen, ht, hJlen, hJclass⟩ :=
      planarHistory_copyHistory_lowerRow_of_ball φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
        ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
        (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
        (fun j => ch.transverse_inj (j.castAdd 1)) _ G₀ G₁ hfaces hinj D o r hr (hb D) hn J hJ
    obtain ⟨p', hp'⟩ := (hg D).1 p
    obtain ⟨J', hJ', ht', hJ'len, hJ'class⟩ :=
      planarHistory_copyHistory_lowerRow_for_slice_of_ball ψ hψ (ch'.W : Set Cube) ch'.T
        ch'.W.finite_toSet ch'.sheet_subset ch'.inj ch'.neighbors (fun j => ch'.V (j.castAdd 1))
        (fun j => ch'.squares (j.castAdd 1)) (fun j => ch'.star (j.castAdd 1))
        (fun j => ch'.transverse_inj (j.castAdd 1)) _ G₀' G₁' hfaces' hinj' _ p' K
        (hK.trans hp'.symm) hlen o r hr (hb' _) hn'
    refine ⟨J', hJ', K, ht, ht', hJlen.trans hJ'len.symm, hJclass.trans hJ'class.symm, ?_, ?_, ?_⟩
    · rw [hK]
      exact planarHistory_componentSliceTiles_subset_tiling φ hφ _ _ _ p
    · rw [hK, ← hp']
      exact planarHistory_componentSliceTiles_subset_tiling ψ hψ _ _ _ p'
    · rw [hK]
      exact localizedSlice_subset_patch φ hφ ch.W H P hP p
  · intro J' hJ'
    obtain ⟨p', K, hK, hlen, ht', hJ'len, hJ'class⟩ :=
      planarHistory_copyHistory_lowerRow_of_ball ψ hψ (ch'.W : Set Cube) ch'.T ch'.W.finite_toSet
        ch'.sheet_subset ch'.inj ch'.neighbors (fun j => ch'.V (j.castAdd 1))
        (fun j => ch'.squares (j.castAdd 1)) (fun j => ch'.star (j.castAdd 1))
        (fun j => ch'.transverse_inj (j.castAdd 1)) _ G₀' G₁' hfaces' hinj' _ o r hr (hb' _) hn' J' hJ'
    obtain ⟨p, hp⟩ := (hg D).2 p'
    obtain ⟨J, hJ, ht, hJlen, hJclass⟩ :=
      planarHistory_copyHistory_lowerRow_for_slice_of_ball φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
        (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
        (fun j => ch.transverse_inj (j.castAdd 1)) _ G₀ G₁ hfaces hinj D p K
        (hK.trans hp) hlen o r hr (hb D) hn
    refine ⟨J, hJ, K, ht, ht', hJlen.trans hJ'len.symm, hJclass.trans hJ'class.symm, ?_, ?_, ?_⟩
    · rw [hK, hp]
      exact planarHistory_componentSliceTiles_subset_tiling φ hφ _ _ _ p
    · rw [hK]
      exact planarHistory_componentSliceTiles_subset_tiling ψ hψ _ _ _ p'
    · rw [hK, hp]
      exact localizedSlice_subset_patch φ hφ ch.W H P hP p

end
end TiltedIsing.Impl.Transfer
