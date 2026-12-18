-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessIff
public import TiltedIsing.Impl.Transfer.InterfaceTranslateGroupTriangles
public import TiltedIsing.Impl.Transfer.InterfaceReferenceCubeTranslate
public import TiltedIsing.Impl.Transfer.InterfaceTranslateColumnHeight

/-! # Translation of group-record inputs -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Taking the union of group atoms commutes with mapping each nested family. -/
theorem interfaceGroupAtoms_map {n a b : ℕ+}
    {M M' : RootingVolumeTorusTiling n a b} (e : InterfaceAtomOf M ↪ InterfaceAtomOf M')
    (G : InterfaceGroupOf M) :
    interfaceGroupAtoms (G.map (Finset.mapEmbedding e).toEmbedding) = (interfaceGroupAtoms G).map e := by
  classical
  ext x
  simp only [interfaceGroupAtoms, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    change x ∈ B.map e at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨y, ⟨B, hB, hy⟩, rfl⟩
  · rintro ⟨y, ⟨B, hB, hy⟩, rfl⟩
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    change e y ∈ B.map e
    exact Finset.mem_map.mpr ⟨y, hy, rfl⟩

/-- The first-stage changed cubes of a group translate with the atoms. -/
theorem interfaceGroupFirstStageSet_translate {n a b : ℕ+}
    {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) :
    interfaceGroupFirstStageSet (G.map (Finset.mapEmbedding
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding) =
      {c | c - u ∈ interfaceGroupFirstStageSet G} := by
  let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' := ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
  change interfaceGroupFirstStageSet (G.map (Finset.mapEmbedding e).toEmbedding) = _
  ext c
  simp only [interfaceGroupFirstStageSet, Set.mem_setOf_eq, interfaceGroupAtoms_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hc⟩
    refine ⟨a, ha, ?_⟩
    change physicalInterfaceCubeTranslate u a.history.lower.intermediate c ≠ (interfaceReferenceSurface M').1 c at hc
    rw [hφ] at hc
    exact hc
  · rintro ⟨a, ha, hc⟩
    refine ⟨e a, ⟨a, ha, rfl⟩, ?_⟩
    change physicalInterfaceCubeTranslate u a.history.lower.intermediate c ≠ (interfaceReferenceSurface M').1 c
    rw [hφ]
    exact hc

/-- The second-stage changed cubes of a group translate with the atoms. -/
theorem interfaceGroupSecondStageSet_translate {n a b : ℕ+}
    {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) :
    interfaceGroupSecondStageSet (G.map (Finset.mapEmbedding
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding) =
      {c | c - u ∈ interfaceGroupSecondStageSet G} := by
  let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' := ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
  change interfaceGroupSecondStageSet (G.map (Finset.mapEmbedding e).toEmbedding) = _
  ext c
  simp only [interfaceGroupSecondStageSet, Set.mem_setOf_eq, interfaceGroupAtoms_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hc⟩
    exact ⟨a, ha, hc⟩
  · rintro ⟨a, ha, hc⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, hc⟩

/-- Enlarged group-triangle footprints commute with translation. -/
theorem interfaceGroupTriangles_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) :
    interfaceGroupTriangles (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding) =
      qHexTranslate (diagonalLattice n a b) (diagProj u)
        (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) := by
  apply interfaceGroupTriangles_translate_of_enlargement u
  intro B _
  exact interfaceWitnessEnlargement_translate U β M M' u hφ B

/-- The reference cube at a translated diagonal site is the translated reference cube. -/
theorem interfaceGroupReferenceCube_translate {n a b : ℕ+}
    (M M' : RootingVolumeTorusTiling n a b) (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (x : HexCoord) :
    referenceCube (interfaceReferenceSurface M').1 (x + diagProj u) =
      referenceCube (interfaceReferenceSurface M).1 x + u := by
  rw [hφ]
  exact referenceCube_cubeTranslate _ u x
    (referenceOccupiedParams_nonempty_of_tilted (interfaceReferenceSurface M).2.choose_spec x)
    (referenceOccupiedParams_bddAbove_of_tilted (interfaceReferenceSurface M).2.choose_spec x)

/-- The relative pattern entry of a group record is translation invariant. -/
theorem interfaceGroupDatum_pattern_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : HexCoord) :
    (interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u)).pattern = (interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x).pattern := by
  change planarRelativePattern _ _ _ = _
  rw [interfaceGroupTriangles_translate U β u hφ G]
  exact planarRelativePattern_qHexTranslate _ _ _

/-- First-stage cube changes in a relative group record are translation invariant. -/
theorem interfaceGroupDatum_firstStage_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : HexCoord) :
    (interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u)).firstStageChanges =
      (interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x).firstStageChanges := by
  change planarRelativeCubeFinset _ _ _ _ _ = _
  rw [interfaceGroupTriangles_translate U β u hφ G, interfaceGroupFirstStageSet_translate u hφ G,
    interfaceGroupReferenceCube_translate M M' u hφ x]
  exact planarRelativeCubeFinset_qHexTranslate _ _ _ _ _

/-- Second-stage cube changes in a relative group record are translation invariant. -/
theorem interfaceGroupDatum_secondStage_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : HexCoord) :
    (interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u)).secondStageChanges =
      (interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x).secondStageChanges := by
  change planarRelativeCubeFinset _ _ _ _ _ = _
  rw [interfaceGroupTriangles_translate U β u hφ G, interfaceGroupSecondStageSet_translate u hφ G,
    interfaceGroupReferenceCube_translate M M' u hφ x]
  exact planarRelativeCubeFinset_qHexTranslate _ _ _ _ _

/-- Complete-history excess is invariant under translation. -/
theorem interfaceCompleteHistory_excess_translate {n a b : ℕ+}
    {φ φ' : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n a b φ hφ) :
    (interfaceTranslateHistory (hφ0' := hφ') u h X).excess = X.excess := by
  obtain ⟨N, hN, _⟩ := X.interfaceAdmissible
  have hi := interfaceTranslate_isingEnergy_of_mem hN u
  have hr := interfaceTranslate_isingEnergy φ φ' u h
  change (TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslate u X.interface) : ℝ) -
    TiltedIsing.isingEnergy n φ'.1 = (TiltedIsing.isingEnergy n X.interface : ℝ) - TiltedIsing.isingEnergy n φ.1
  rw [hi, hr]

/-- The excess entry in a group record is translation invariant. -/
theorem interfaceGroupDatum_excess_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : HexCoord) :
    (interfaceGroupDatum (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u)).excess = (interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x).excess := by
  change (∑ a ∈ interfaceGroupAtoms _, ⌊a.history.excess⌋₊) = _
  rw [interfaceGroupAtoms_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change ⌊(interfaceTranslateHistory u hφ a.history).excess⌋₊ = ⌊a.history.excess⌋₊
  rw [interfaceCompleteHistory_excess_translate]

end
end TiltedIsing.Impl.Transfer
