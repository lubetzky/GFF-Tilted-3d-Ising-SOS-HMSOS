-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestriction

/-! # Auxiliary plaquette changes are carried by expanded reference footprints -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Every projected triangle lies in the matching tile of a lifted reference face. -/
theorem auxiliaryReference_covers_triangle (S : InterfaceMatchingSector) (v : HexVertex) :
    ∃ q ∈ orientedReferenceFaces (auxiliaryReference S), v ∈ projectedPlaquetteTriangles q.1 := by
  let M := S.planeMatching
  have htile : ∃ p, v = blackVertex p ∨ v = M.mate (blackVertex p) := by
    obtain ⟨p, b⟩ := v
    cases b
    · obtain ⟨i, hi⟩ := (honeycomb_adj_white_iff p _).mp (M.adjacent (whiteVertex p))
      exact ⟨honeycombWhiteNeighborCoord p i, Or.inr (by
        have hinv := M.involutive (whiteVertex p)
        rw [hi] at hinv
        exact hinv.symm)⟩
    · exact ⟨p, Or.inl rfl⟩
  obtain ⟨p, hv⟩ := htile
  let b : Bond := (matchingFaceCube M p, M.val (blackVertex p))
  have hb := matchingFaceCube_surface M p
  refine ⟨(b, true), ⟨?_, hb.1⟩, ?_⟩
  · change matchingSurface M b.1 ≠ matchingSurface M (b.1 + TiltedIsing.unitVec b.2)
    rw [hb.1, hb.2]
    decide
  · change v ∈ projectedPlaquetteTriangles b
    simp only [projectedPlaquetteTriangles, b, matchingFaceCube_edge,
      Finset.mem_insert, Finset.mem_singleton]
    exact hv

/-- The first projected triangle of a bond is common to its two endpoint cubes. -/
theorem plaquette_firstTriangle_mem_both_endpoints (b : Bond) :
    (plaquetteEdge b.1 b.2).1 ∈ cubeProjectionTriangles b.1 ∧
      (plaquetteEdge b.1 b.2).1 ∈ cubeProjectionTriangles (b.1 + TiltedIsing.unitVec b.2) := by
  constructor
  · apply Finset.mem_biUnion.mpr
    exact ⟨(b.2, true), Finset.mem_univ _, by simp [cubeBoundaryBond, projectedPlaquetteTriangles]⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨(b.2, false), Finset.mem_univ _, by simp [cubeBoundaryBond, projectedPlaquetteTriangles]⟩

/-- A changed bond puts every reference tile covering its first triangle in a retained footprint. -/
theorem auxiliaryPlaquetteChange_owner {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent X → Prop)
    (b : Bond) {q : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces (auxiliaryReference S))
    (hvq : (plaquetteEdge b.1 b.2).1 ∈ projectedPlaquetteTriangles q.1)
    (hb : ¬ (IsReferencePlaquette (cylInterfaceRestrictedInterface X.history keep) b ↔
      IsReferencePlaquette (auxiliaryReference S) b)) :
    ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
      cylOrientedFace (auxiliaryPeriodMap S) q ∈ auxiliaryHistoryExpandedFootprint X B := by
  let σ := cylInterfaceRestrictedInterface X.history keep
  let φ := auxiliaryReference S
  have hEnds : σ b.1 ≠ φ b.1 ∨
      σ (b.1 + TiltedIsing.unitVec b.2) ≠ φ (b.1 + TiltedIsing.unitVec b.2) := by
    by_contra! h
    apply hb
    change (σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) ↔
      (φ b.1 ≠ φ (b.1 + TiltedIsing.unitVec b.2))
    rw [h.1, h.2]
  rcases hEnds with h | h
  · exact auxiliaryRestrictedInterface_changedCube_mem_footprint X keep b.1 h hq hvq
      (plaquette_firstTriangle_mem_both_endpoints b).1
  · exact auxiliaryRestrictedInterface_changedCube_mem_footprint X keep
      (b.1 + TiltedIsing.unitVec b.2) h hq hvq (plaquette_firstTriangle_mem_both_endpoints b).2

/-- If restricting an auxiliary history changes the disagreement of a bond, its first
projected triangle lies in a reference face orbit retained by that restriction. -/
theorem auxiliaryRestrictedInterface_plaquetteChange_mem_footprint {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent X → Prop)
    (b : Bond)
    (hb : ¬ (IsReferencePlaquette (cylInterfaceRestrictedInterface X.history keep) b ↔
      IsReferencePlaquette (auxiliaryReference S) b)) :
    ∃ q ∈ orientedReferenceFaces (auxiliaryReference S),
      (plaquetteEdge b.1 b.2).1 ∈ projectedPlaquetteTriangles q.1 ∧
      ∃ B : AuxiliaryHistoryBaseComponent X, keep B ∧
        cylOrientedFace (auxiliaryPeriodMap S) q ∈ auxiliaryHistoryExpandedFootprint X B := by
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S (plaquetteEdge b.1 b.2).1
  exact ⟨q, hq, hvq, auxiliaryPlaquetteChange_owner X keep b hq hvq hb⟩

/-- Two different expanded blocks of the same auxiliary history cannot both switch the
disagreement on the same lifted bond. -/
theorem auxiliaryRestrictedInterface_plaquetteChange_unique_block {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (b : Bond)
    {K K' : Finset (AuxiliaryHistoryBaseComponent X)}
    (hK : K ∈ auxiliaryHistoryExpandedComponents X)
    (hK' : K' ∈ auxiliaryHistoryExpandedComponents X)
    (hb : ¬ (IsReferencePlaquette
      (cylInterfaceRestrictedInterface X.history (· ∈ K)) b ↔
      IsReferencePlaquette (auxiliaryReference S) b))
    (hb' : ¬ (IsReferencePlaquette
      (cylInterfaceRestrictedInterface X.history (· ∈ K')) b ↔
      IsReferencePlaquette (auxiliaryReference S) b)) :
    K = K' := by
  let v := (plaquetteEdge b.1 b.2).1
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
  obtain ⟨B, hB, hqB⟩ := auxiliaryPlaquetteChange_owner X (· ∈ K) b hq hvq hb
  obtain ⟨B', hB', hqB'⟩ := auxiliaryPlaquetteChange_owner X (· ∈ K') b hq hvq hb'
  by_contra hn
  have hd := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.2 hK hK' hn B hB B' hB').2
  exact Finset.disjoint_left.mp hd hqB hqB'

end
end TiltedIsing.Impl.Interface
