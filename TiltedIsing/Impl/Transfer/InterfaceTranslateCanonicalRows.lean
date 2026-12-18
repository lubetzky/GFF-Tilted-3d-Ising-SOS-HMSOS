-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateCanonicalIncidence
public import TiltedIsing.Impl.Transfer.InterfaceTranslateRows
public import TiltedIsing.Impl.Transfer.InterfaceTranslateCoverInverse
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistorySlices
public import TiltedIsing.Impl.Transfer.InterfaceTranslateRowOrientation

/-! # Translation of admissible row representatives -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Translating a row preserves injectivity of its periodic tile projection. -/
theorem interfaceTranslateRow_injective {n a b : ℕ+} (v : Cube) (J : StraightRow)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) :
    Set.InjOn (projectPeriodicTile n a b)
      ((translatedRow (-diagProj v) J).tiles : Set _) := by
  intro x hx y hy hxy
  rw [translatedRow_tiles, translatedPattern, Equiv.finsetCongr_apply,
    Finset.map_eq_image, Finset.coe_image] at hx hy
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  apply congrArg (translatedEdge (-diagProj v))
  apply hinj hx hy
  apply (sosPeriodicTileTranslate n a b (-diagProj v)).injective
  simpa [edgeTranslationEquiv, sosPeriodicTileTranslate_project] using hxy

/-- Every admissible row translates to an admissible row of the same direction. -/
theorem interfaceTranslateRow_admissible {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (J : StraightRow)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) :
    (((translatedRow (-diagProj v) J).tiles : Set _) ⊆
        surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
      Set.InjOn (projectPeriodicTile n a b) ((translatedRow (-diagProj v) J).tiles : Set _)) ∧
      (translatedRow (-diagProj v) J).direction = J.direction := by
  exact ⟨⟨interfaceTranslateRow_subset hφ v J hJ.1,
    interfaceTranslateRow_injective v J hJ.2⟩, rfl⟩

/-- Every admissible representative of a projected set transports to a representative
of its translated set, preserving direction. -/
theorem interfaceTranslateRow_projected_admissible {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (S : Finset (PeriodicTile n a b)) (J : StraightRow)
    (hS : S = J.tiles.image (projectPeriodicTile n a b))
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) :
    ∃ K : StraightRow,
      K.tiles.image (projectPeriodicTile n a b) =
        S.image (sosPeriodicTileTranslate n a b (-diagProj v)) ∧
      ((K.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
        Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _)) ∧
      K.direction = J.direction := by
  refine ⟨translatedRow (-diagProj v) J, ?_, interfaceTranslateRow_admissible hφ v J hJ⟩
  rw [interfaceTranslateRow_project, hS]

/-- Translation preserves and reflects the existence of an admissible representative in
any fixed row direction. -/
theorem interfaceTranslateRow_direction_exists_iff {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (S : Finset (PeriodicTile n a b)) (d : Fin 2) :
    (∃ J : StraightRow, S = J.tiles.image (projectPeriodicTile n a b) ∧
      ((J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) ∧ J.direction = d) ↔
    (∃ J : StraightRow,
      S.image (sosPeriodicTileTranslate n a b (-diagProj v)) =
        J.tiles.image (projectPeriodicTile n a b) ∧
      ((J.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) ∧ J.direction = d) := by
  classical
  constructor
  · rintro ⟨J, hS, hJ, hd⟩
    obtain ⟨K, hK, hv, hdir⟩ := interfaceTranslateRow_projected_admissible hφ v S J hS hJ
    exact ⟨K, hK.symm, hv, hdir.trans hd⟩
  · rintro ⟨J, hS, hJ, hd⟩
    have hφ' := sosLocalitySurfaceShift_monotone v φ hφ
    obtain ⟨K, hK, hv, hdir⟩ := interfaceTranslateRow_projected_admissible hφ' (-v)
      (S.image (sosPeriodicTileTranslate n a b (-diagProj v))) J hS hJ
    have hsurface : sosLocalitySurfaceShift (-v) (sosLocalitySurfaceShift v φ) = φ :=
      (sosLocalitySurfaceShiftEquiv n a b v).left_inv φ
    have hneg : -diagProj (-v) = -(-diagProj v) := by
      rcases v with ⟨x, y, z⟩
      ext <;> simp [diagProj] <;> omega
    have hcancel (q : PeriodicTile n a b) :
        sosPeriodicTileTranslate n a b (-diagProj (-v))
          (sosPeriodicTileTranslate n a b (-diagProj v) q) = q := by
      rw [hneg]
      exact interfacePeriodicTileShift_neg n a b (-diagProj v) q
    have hset : (S.image (sosPeriodicTileTranslate n a b (-diagProj v))).image
        (sosPeriodicTileTranslate n a b (-diagProj (-v))) = S := by
      ext q
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, ⟨r, hr, rfl⟩, hp⟩
        have he : r = q := (hcancel r).symm.trans hp
        simpa only [he] using hr
      · intro hq
        exact ⟨_, ⟨q, hq, rfl⟩, hcancel q⟩
    refine ⟨K, ?_, ?_, hdir.trans hd⟩
    · exact hset.symm.trans hK.symm
    · simpa only [hsurface] using hv

local instance interfaceTranslateCanonicalRowsTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Canonically selected nonsingleton pieces have the same direction after translation. -/
theorem canonicalProjectedPiece_direction_translate_of_nonSingleton {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (S : Finset (PeriodicTile n a b))
    (hS : ∃ P : StackCoverPiece, S = projectedPieceTiles n a b P ∧
      ∀ J, P = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hT : ∃ P : StackCoverPiece,
      S.image (sosPeriodicTileTranslate n a b (-diagProj v)) = projectedPieceTiles n a b P ∧
      ∀ J, P = .inr J → (J.tiles : Set _) ⊆
        surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hs : ¬ ∃ e, S = projectedPieceTiles n a b (.inl e)) :
    ∃ J K, canonicalProjectedPiece n a b S
        (fun J => (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) hS = .inr J ∧
      canonicalProjectedPiece n a b (S.image (sosPeriodicTileTranslate n a b (-diagProj v)))
        (fun J => (J.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
          Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) hT = .inr K ∧
      J.direction = K.direction := by
  classical
  let t := sosPeriodicTileTranslate n a b (-diagProj v)
  have ht : ¬ ∃ e, S.image t = projectedPieceTiles n a b (.inl e) := by
    rintro ⟨e, he⟩
    have hc : S.card = 1 := by
      have hc' : (S.image t).card = 1 := by rw [he]; simp [projectedPieceTiles]
      simpa only [Finset.card_image_of_injective _ t.injective] using hc'
    obtain ⟨e', he'⟩ := canonicalProjectedPiece_card_one n a b S _ hS hc
    apply hs
    refine ⟨e', ?_⟩
    simpa only [he'] using (canonicalProjectedPiece_spec n a b S _ hS).1
  have hz : (∃ J, S = projectedPieceTiles n a b (.inr J) ∧
      ((J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) ∧ J.direction = 0) ↔
    (∃ J, S.image t = projectedPieceTiles n a b (.inr J) ∧
      ((J.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
        Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _)) ∧ J.direction = 0) := by
    simpa only [projectedPieceTiles, t, Finset.ext_iff, Finset.mem_image] using
      interfaceTranslateRow_direction_exists_iff hφ v S 0
  exact canonicalProjectedPiece_direction_eq_of_zero_iff n a b S (S.image t) _ _ hS hT hs ht hz

/-- Corresponding nonsingleton actual incidences select rows of the same direction. -/
theorem sosActualPieceRow_direction_translate_of_nonSingleton {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) (i : SosStackCoverActualPieceIndex h C)
    (hs : ¬ ∃ e, (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
          projectedPieceTiles n a b (.inl e)) :
    ∃ J K, sosStackCoverActualPieceRow h C i = .inr J ∧
      sosStackCoverActualPieceRow (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C)
        (sosPeriodicStackCoverSliceShift h C v i) = .inr K ∧ J.direction = K.direction := by
  let h' := sosLocalityHistoryShift v h
  let C' := (sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C
  let j := sosPeriodicStackCoverSliceShift h C v i
  have he : (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
      (sosStackCoverTileToPeriodicTile (φ := sosLocalitySurfaceShift v φ)
        (hφ := sosLocalitySurfaceShift_monotone v φ hφ)) =
    ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
    rw [sosStackCoverActualPieceRow_occurrence_eq h' C' j,
      sosStackCoverActualPieceRow_occurrence_eq h C i]
    have hh := sosPeriodicStackCoverSliceShift_tiles h C v i
    apply Finset.ext
    intro q
    simpa only [Finset.mem_image, sosStackCoverComponentPeriodicPieces, h', C', j] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => q ∈ F) hh)
  have aux (S T : Finset (PeriodicTile n a b))
      (hS : ∃ P : StackCoverPiece, S = projectedPieceTiles n a b P ∧
        ∀ J, P = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
      (hT : ∃ P : StackCoverPiece, T = projectedPieceTiles n a b P ∧
        ∀ J, P = .inr J → (J.tiles : Set _) ⊆
          surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
          Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
      (heq : T = S.image (sosPeriodicTileTranslate n a b (-diagProj v)))
      (hn : ¬ ∃ e, S = projectedPieceTiles n a b (.inl e)) :
      ∃ J K, canonicalProjectedPiece n a b S _ hS = .inr J ∧
        canonicalProjectedPiece n a b T _ hT = .inr K ∧ J.direction = K.direction := by
    subst T
    exact canonicalProjectedPiece_direction_translate_of_nonSingleton hφ v S hS hT hn
  change ∃ J K, sosStackCoverActualPieceRow h C i = .inr J ∧
    sosStackCoverActualPieceRow h' C' j = .inr K ∧ J.direction = K.direction
  cases i <;> cases hj : j <;> unfold sosStackCoverActualPieceRow <;>
    apply aux _ _ _ _
  all_goals first
    | simpa only [hj, sosStackCoverActualPieceCandidate] using he
    | simpa only [sosStackCoverActualPieceCandidate] using hs

/-- Incidences with at least two projected tiles select rows of the same direction after
translation. -/
theorem sosActualPieceRow_direction_translate_of_card_ge_two {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) (i : SosStackCoverActualPieceIndex h C)
    (hcard : 2 ≤ ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card) :
    ∃ J K, sosStackCoverActualPieceRow h C i = .inr J ∧
      sosStackCoverActualPieceRow (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C)
        (sosPeriodicStackCoverSliceShift h C v i) = .inr K ∧ J.direction = K.direction := by
  apply sosActualPieceRow_direction_translate_of_nonSingleton h C v i
  rintro ⟨e, he⟩
  have hc : ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card = 1 := by
    rw [he]
    simp [projectedPieceTiles]
  omega

/-- A translated actual incidence with at least two tiles preserves the entire row class. -/
theorem sosActualPieceRow_class_translate_of_card_ge_two {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n a b φ hφ) (C : (historyOverlapGraph h).ConnectedComponent)
    (v : Cube) (i : SosStackCoverActualPieceIndex h C)
    (hcard : 2 ≤ ((sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))).card) :
    ∃ J K, sosStackCoverActualPieceRow h C i = .inr J ∧
      sosStackCoverActualPieceRow (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C)
        (sosPeriodicStackCoverSliceShift h C v i) = .inr K ∧ rowClass K = rowClass J := by
  obtain ⟨J, K, hJ, hK, hd⟩ := sosActualPieceRow_direction_translate_of_card_ge_two h C v i hcard
  have hlen : 0 < J.length := by
    by_contra hn
    have hz : J.length = 0 := Nat.eq_zero_of_not_pos hn
    rw [sosStackCoverActualPieceRow_occurrence_eq h C i, hJ] at hcard
    simp [projectedPieceTiles, StraightRow.tiles, hz] at hcard
  have hp := sosPeriodicStackCoverSliceShift_tiles h C v i
  simp only [sosStackCoverComponentPeriodicPieces, hJ, hK] at hp
  have hproj : K.tiles.image (projectPeriodicTile n a b) =
      (J.tiles.image (projectPeriodicTile n a b)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)) := by
    ext q
    simpa only [projectedPieceTiles, Finset.mem_image] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => q ∈ F) hp)
  have ho := interfaceTranslatedRows_orientation_eq (n := n) (a := a) (b := b) v J K hlen (by
    ext q
    simpa only [Finset.mem_image] using
      Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => q ∈ F) hproj))
  exact ⟨J, K, hJ, hK, by simp only [rowClass, ho, hd]⟩

end
end TiltedIsing.Impl.Transfer
