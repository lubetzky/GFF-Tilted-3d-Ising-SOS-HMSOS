-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasCommonPatternTransport
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasInterface
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassTiles

/-! # Cover rows of actual marked gas components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Every cover piece of an actual gas component has its projected tiles in the
component pattern. Rows also lie in the reference surface and project injectively.
These are three of the row hypotheses in the slice transport theorem. -/
theorem interfaceMarkedGas_actualCover_piece
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (_hB : Sum.inl B ∈ g.support)
    (i : ↥(familyPieces B.1)) :
    projectedPieceTiles n Θ₁ Θ₂ i.1 ⊆ familyTiles B.1 ∧
      ∀ J, i.1 = Sum.inr J →
        (J.tiles : Set _) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1 ∧
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  constructor
  · intro x hx
    have h : x ∈ ⋃ p ∈ familyPieces B.1, (projectedPieceTiles n Θ₁ Θ₂ p : Set _) :=
      Set.mem_iUnion₂.mpr ⟨i.1, i.2, hx⟩
    rw [familyPieces_tiles] at h
    exact h
  · intro J hJ
    exact familyPieces_rows B.1 i.2 hJ

/-- The tiles of a component in the support of a gas configuration lie in the
face tiles of the actual gas pattern. -/
theorem interfaceMarkedGas_actualCover_subset_pattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support) :
    familyTiles B.1 ⊆ faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) ((interfaceMarkedGasData U hn M β t).pattern g) := by
  rw [← faceSetTiles_familyPattern M B.1]
  apply faceSetTiles_mono
  intro q hq
  simp only [GasData.pattern, Finset.mem_biUnion]
  refine ⟨Sum.inl B, hB, ?_⟩
  exact interfaceWitnessEnlargement_cover U β M B.1 hq

/-- A retained row of an actual component has its entire projected tube in the
gas pattern whenever the component has a witness. -/
theorem interfaceMarkedGas_actualRetainedRow_tube_subset_pattern
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hW : InterfaceWitnessAt U β M B.1 W)
    (i : ↥(familyPieces B.1)) (J : StraightRow) (hi : i.1 = Sum.inr J)
    (hL : historyLength β ≤ (J.length : ℝ)) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      J (historyRadius β) ⊆
      (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
        ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  let p : ↥(familyPieces B.1) → StackCoverPiece := fun i => i.1
  have hr : i ∈ retainedRows p (historyLength β) :=
    (mem_retainedRows_iff_exists p (historyLength β) i).2 ⟨J, hi, hL⟩
  let j : ↥(retainedRows p (historyLength β)) := ⟨i, hr⟩
  have heq : retainedRow p (historyLength β) j = J :=
    Sum.inr.inj ((retainedRow_piece p (historyLength β) j).symm.trans hi)
  intro x hx
  have hxW : x ∈ W := by
    change x ∈ (W : Set _)
    rw [hW.2.1.construction]
    left
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    change x ∈ projectedTube n Θ₁ Θ₂ _ (retainedRow p (historyLength β) j) _
    rw [heq]
    exact hx
  have hxE : x ∈ faceSetTiles (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) (interfaceWitnessEnlargement U β M B.1) := by
    rwa [faceSetTiles_enlargement_of_witness M U β B.1 hW]
  apply faceSetTiles_mono _ hxE
  intro q hq
  simp only [GasData.pattern, Finset.mem_biUnion]
  exact ⟨Sum.inl B, hB, hq⟩

/-- At admissible scales the retained tubes of every low-cost actual component
are contained in its gas pattern. -/
theorem interfaceMarkedGas_actualLowCost_retainedTube_subset_pattern :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        InterfaceExpandedComponentLowCost β M B.1 →
        ∀ (i : ↥(familyPieces B.1)) (J : StraightRow), i.1 = Sum.inr J →
          historyLength β ≤ (J.length : ℝ) →
          projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage (interfaceReferenceSurface M).1)
            J (historyRadius β) ⊆
            (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
              ((interfaceMarkedGasData U hn M β t).pattern g) : Set _) := by
  obtain ⟨β₀, hβ₀⟩ := interface_witnessAt_exists
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M t g B hB hsys hlow i J hi hL
  have hmem : B.1 ∈ interfacePerturbedExpandedComponents B.1 := by
    rw [B.2.2.2]
    exact Finset.mem_singleton_self _
  have hconn := interfaceExpandedComponentPattern_footprint_connected B.1 hmem
  rw [interfaceFaceFootprint_coe] at hconn
  obtain ⟨W, hW⟩ := hβ₀ U β hβ M B.1 B.2.2.1 hconn hsys hlow
  exact interfaceMarkedGas_actualRetainedRow_tube_subset_pattern U hn M β t g B hB W hW i J hi hL

end
end TiltedIsing.Impl.Interface
