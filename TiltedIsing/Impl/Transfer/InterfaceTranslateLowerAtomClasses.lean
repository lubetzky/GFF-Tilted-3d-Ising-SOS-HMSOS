-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowerClasses
public import TiltedIsing.Impl.Transfer.InterfaceTranslateCover

/-! # Class-preserving translation of atom lower covers -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance interfaceTranslateLowerAtomClassesTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Lower-cover rows of an atom have class-preserving translated counterparts. -/
theorem interfaceAtomLowerPieces_class_forward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {p : StackCoverPiece} (hp : p ∈ atomLowerPieces G)
    (hcard : 2 ≤ (projectedPieceTiles n a b p).card) :
    ∃ q ∈ atomLowerPieces (interfaceAtomTr (hφ0' := hφ') u h G),
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) ∧
      ∀ J K, p = .inr J → q = .inr K → rowClass K = rowClass J := by
  obtain ⟨C, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q, hq, he, hc⟩ := interfaceTranslateLowerPieces_class_forward G.history.lower C (-u) hp hcard
  refine ⟨q, ?_, ?_, hc⟩
  · unfold atomLowerPieces
    have hh := interfaceTranslateTwoStep_heq_sosShift (hφ' := hφ') u h G.history.lower
    have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
      apply Subtype.ext
      rw [h]
      funext c
      simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
    cases hs
    have hh' := eq_of_heq hh
    rw [interfaceAtomTr_history, interfaceTranslateHistory_lower, hh']
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hq⟩
  · rw [interfacePeriodicTileShift_eq_sos]
    exact he

/-- Every translated lower-cover row of an atom has a class-preserving original counterpart. -/
theorem interfaceAtomLowerPieces_class_backward
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ)
    {q : StackCoverPiece} (hq : q ∈ atomLowerPieces (interfaceAtomTr (hφ0' := hφ') u h G))
    (hcard : 2 ≤ (projectedPieceTiles n a b q).card) :
    ∃ p ∈ atomLowerPieces G,
      projectedPieceTiles n a b q = (projectedPieceTiles n a b p).image
        (periodicTileShift n a b (diagProj u)) ∧
      ∀ J K, p = .inr J → q = .inr K → rowClass K = rowClass J := by
  have hh := interfaceTranslateTwoStep_heq_sosShift (hφ' := hφ') u h G.history.lower
  have hs : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  cases hs
  have hh' := eq_of_heq hh
  unfold atomLowerPieces at hq
  rw [interfaceAtomTr_history, interfaceTranslateHistory_lower, hh'] at hq
  obtain ⟨C', _, hq⟩ := Finset.mem_biUnion.mp hq
  let e := (sosLocalityHistoryShift_graphIso (-u) G.history.lower).connectedComponentEquiv
  obtain ⟨C, rfl⟩ := e.surjective C'
  obtain ⟨p, hp, he, hc⟩ := interfaceTranslateLowerPieces_class_backward G.history.lower C (-u) hq hcard
  refine ⟨p, Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hp⟩, ?_, hc⟩
  rw [interfacePeriodicTileShift_eq_sos]
  exact he

end
end TiltedIsing.Impl.Transfer
