-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorWallRows
public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorExpandedPattern
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClasses
import TiltedIsing.Impl.Interface.InterfaceFamilyRowRemainder
import TiltedIsing.Impl.Sos.MixedEnvelopesWitnessReindex
import TiltedIsing.Impl.Sos.SmallLocalityTubeIntrinsic

/-! # The deterministic family-level stack under diagonal reanchoring -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- An actual atom row retains its projected tiles, class and size under
reanchoring, in both directions. -/
theorem atomRows_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    let matchRow := fun J J' : StraightRow =>
      projectedPieceTiles n a b (.inr J') = projectedPieceTiles n a b (.inr J) ∧
        J'.length = J.length ∧ rowClass J' = rowClass J
    (∀ J, .inr J ∈ atomPieces z →
      ∃ J', .inr J' ∈ atomPieces (z.diagonalTranslate K) ∧ matchRow J J') ∧
    (∀ J', .inr J' ∈ atomPieces (z.diagonalTranslate K) →
      ∃ J, .inr J ∈ atomPieces z ∧ matchRow J J') := by
  intro matchRow
  obtain ⟨f, g⟩ := atomVerticalRows_diagonalTranslate z K
  simp only [atomPieces, Finset.mem_union, atomLowerPieces_diagonalTranslate]
  constructor
  · rintro J (h | h)
    · exact ⟨J, Or.inl h, rfl, rfl, rfl⟩
    · obtain ⟨J', h', hm⟩ := f J h
      exact ⟨J', Or.inr h', hm⟩
  · rintro J' (h | h)
    · exact ⟨J', Or.inl h, rfl, rfl, rfl⟩
    · obtain ⟨J, h', hm⟩ := g J' h
      exact ⟨J, Or.inr h', hm⟩

/-- Diagonal reanchoring preserves the actual remainder and every class
of retained tubes, as well as their family-level stack union. -/
theorem familyPeriodicStackParts_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) (L R : ℝ) :
    let ψ := sosMixedLiftTranslateReference K φ
    let B' := B.image (fun z => z.diagonalTranslate K)
    let p := fun q : ↥(familyPieces B) => q.1
    let p' := fun q : ↥(familyPieces B') => q.1
    periodicRowRemainder n a b (familyTiles B') p' L =
        periodicRowRemainder n a b (familyTiles B) p L ∧
      (∀ r, projectedTubeClassTiles n a b (surfacePlaquetteImage ψ.1)
        (retainedRow p' L) r R = projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
        (retainedRow p L) r R) ∧
      periodicStackEnlargement n a b (surfacePlaquetteImage ψ.1) (familyTiles B') p' L R =
        periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) (familyTiles B) p L R := by
  intro ψ B' p p'
  have hφψ : surfacePlaquetteImage ψ.1 = surfacePlaquetteImage φ.1 :=
    sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
  have f (J : StraightRow) (hJ : .inr J ∈ familyPieces B) :
      ∃ J', .inr J' ∈ familyPieces B' ∧
        projectedPieceTiles n a b (.inr J') = projectedPieceTiles n a b (.inr J) ∧
        J'.length = J.length ∧ rowClass J' = rowClass J := by
    obtain ⟨z, hz, hr⟩ := (familyPieces_row_mem_iff B J).mp hJ
    obtain ⟨J', h', he, hl, hc⟩ := (atomRows_diagonalTranslate z K).1 J hr
    exact ⟨J', (familyPieces_row_mem_iff B' J').mpr
      ⟨z.diagonalTranslate K, Finset.mem_image.mpr ⟨z, hz, rfl⟩, h'⟩, he, hl, hc⟩
  have g (J' : StraightRow) (hJ' : .inr J' ∈ familyPieces B') :
      ∃ J, .inr J ∈ familyPieces B ∧
        projectedPieceTiles n a b (.inr J') = projectedPieceTiles n a b (.inr J) ∧
        J'.length = J.length ∧ rowClass J' = rowClass J := by
    obtain ⟨u, hu, hr⟩ := (familyPieces_row_mem_iff B' J').mp hJ'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨J, h, he, hl, hc⟩ := (atomRows_diagonalTranslate z K).2 J' hr
    exact ⟨J, (familyPieces_row_mem_iff B J).mpr ⟨z, hz, h⟩, he, hl, hc⟩
  have hrow (J : StraightRow) (hJ : .inr J ∈ familyPieces B)
      (J' : StraightRow) (hJ' : .inr J' ∈ familyPieces B')
      (he : projectedPieceTiles n a b (.inr J') = projectedPieceTiles n a b (.inr J)) :
      projectedTube n a b (surfacePlaquetteImage φ.1) J' R =
        projectedTube n a b (surfacePlaquetteImage φ.1) J R := by
    apply sosSmallLocality_projectedTube_eq_of_tileImage_eq (physicalFootprintReference φ hφ)
      J' J R
    · change (J'.tiles : Set _) ⊆ surfacePlaquetteImage φ.1
      rw [← hφψ]
      exact (familyPieces_rows B' hJ' rfl).1
    · exact (familyPieces_rows B hJ rfl).1
    · exact he
  have htube : (⋃ i : ↥(retainedRows p' L), projectedTube n a b
        (surfacePlaquetteImage φ.1) (retainedRow p' L i) R) =
      ⋃ i : ↥(retainedRows p L), projectedTube n a b
        (surfacePlaquetteImage φ.1) (retainedRow p L i) R := by
    ext t
    rw [mem_periodicRetainedTubeUnion_iff, mem_periodicRetainedTubeUnion_iff]
    constructor
    · rintro ⟨i, J', hi, hl, ht⟩
      have hi' : .inr J' ∈ familyPieces B' := hi ▸ i.2
      obtain ⟨J, hJ, he, hlen, _⟩ := g J' hi'
      exact ⟨⟨.inr J, hJ⟩, J, rfl, hlen ▸ hl, hrow J hJ J' hi' he ▸ ht⟩
    · rintro ⟨i, J, hi, hl, ht⟩
      have hi' : .inr J ∈ familyPieces B := hi ▸ i.2
      obtain ⟨J', hJ', he, hlen, _⟩ := f J hi'
      exact ⟨⟨.inr J', hJ'⟩, J', rfl, hlen.symm ▸ hl, (hrow J hi' J' hJ' he).symm ▸ ht⟩
  have hrem : periodicRowRemainder n a b (familyTiles B') p' L =
      periodicRowRemainder n a b (familyTiles B) p L := by
    ext t
    rw [familyRowRemainder_mem_iff, familyRowRemainder_mem_iff, familyTiles_diagonalTranslate]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨u, hu, J', hr, hl, ht⟩
      have hi := (familyPieces_row_mem_iff B' J').mpr ⟨u, hu, hr⟩
      obtain ⟨J, hJ, he, hlen, _⟩ := g J' hi
      obtain ⟨z, hz, hj⟩ := (familyPieces_row_mem_iff B J).mp hJ
      exact ⟨z, hz, J, hj, hlen ▸ hl, he ▸ ht⟩
    · rintro ⟨z, hz, J, hr, hl, ht⟩
      have hi := (familyPieces_row_mem_iff B J).mpr ⟨z, hz, hr⟩
      obtain ⟨J', hJ', he, hlen, _⟩ := f J hi
      obtain ⟨u, hu, hj⟩ := (familyPieces_row_mem_iff B' J').mp hJ'
      exact ⟨u, hu, J', hj, hlen.symm ▸ hl, he.symm ▸ ht⟩
  refine ⟨hrem, ?_, ?_⟩
  · intro r
    have memClass {ι : Type} [Fintype ι] (pieces : ι → StackCoverPiece)
        (t : PeriodicTile n a b) :
        t ∈ projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
            (retainedRow pieces L) r R ↔
          ∃ i : ↥(retainedRows pieces L), rowClass (retainedRow pieces L i) = r ∧
            t ∈ projectedTube n a b (surfacePlaquetteImage φ.1) (retainedRow pieces L i) R := by
      unfold projectedTubeClassTiles tubeClass
      simp only [Set.Finite.mem_toFinset, Set.image_iUnion, Set.mem_iUnion, Finset.mem_univ,
        exists_const, exists_prop]
      rfl
    rw [hφψ]
    ext t
    rw [memClass, memClass]
    constructor
    · rintro ⟨i, hc, ht⟩
      let J' := retainedRow p' L i
      have hi' : .inr J' ∈ familyPieces B' := retainedRow_piece p' L i ▸ i.1.2
      obtain ⟨J, hJ, he, hl, hcl⟩ := g J' hi'
      have hsource := (familyPieces_retainedRow_iff B L J).mpr
        ⟨(familyPieces_row_mem_iff B J).mp hJ, hl ▸ retainedRow_length p' L i⟩
      obtain ⟨j, rfl⟩ := hsource
      exact ⟨j, hcl.symm.trans hc, hrow _ hJ J' hi' he ▸ ht⟩
    · rintro ⟨i, hc, ht⟩
      let J := retainedRow p L i
      have hi' : .inr J ∈ familyPieces B := retainedRow_piece p L i ▸ i.1.2
      obtain ⟨J', hJ', he, hl, hcl⟩ := f J hi'
      have htarget := (familyPieces_retainedRow_iff B' L J').mpr
        ⟨(familyPieces_row_mem_iff B' J').mp hJ', hl.symm ▸ retainedRow_length p L i⟩
      obtain ⟨j, rfl⟩ := htarget
      exact ⟨j, hcl.trans hc, (hrow J hi' _ hJ' he).symm ▸ ht⟩
  · unfold periodicStackEnlargement
    rw [hφψ, htube, hrem]

/-- Diagonal reanchoring commutes with the actual periodic family stack. -/
theorem familyPeriodicStack_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) (L R : ℝ) :
    let ψ := sosMixedLiftTranslateReference K φ
    let B' := B.image (fun z => z.diagonalTranslate K)
    periodicStackEnlargement n a b (surfacePlaquetteImage ψ.1) (familyTiles B')
      (fun p : ↥(familyPieces B') => p.1) L R =
      periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) (familyTiles B)
        (fun p : ↥(familyPieces B) => p.1) L R :=
  (familyPeriodicStackParts_diagonalTranslate B K L R).2.2

end
end TiltedIsing.Impl.Interface
