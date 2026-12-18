-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyAtomRowTransport
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartCarried

/-! # The actual family stack on charts of a planar reference swap

Statement (conditional chart transport, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §4 [`sec:model-grassmann`]).
The paired atoms are the actual copies of a confined planar history and
its reference swap. Each quotient family is the family passed to
`familyTiles` and `familyPieces`. A common planar patch contains their
expanded footprint, all base row tiles and the tube closure at the
chosen radius. Both deterministic quotient stacks are the images of a
single stack in that patch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical
noncomputable section
local instance chartSwapTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- The actual chart data for a pair of periodic atoms obtained by a planar
reference swap. The lower and third-stage fields concern the same history. -/
structure InterfaceAtomChartSwap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (o : DiagonalPoint) (r : ℝ)
    (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ) where
  history : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)
  lowerFootprint : ∀ d, history.lower.assignedFootprint d ⊆ P
  verticalFootprint : ∀ d : ↥history.vertical, history.assignedFootprint (.inr d) ⊆ P
  lowerConfined : history.lower.modificationWindow ⊆ ch.W
  verticalConfined : ∀ d ∈ history.vertical, ∀ c, c ∉ ch.W → d.1.1 c = history.lower.finalState.1 c
  lowerConfined' :
    (interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) history P lowerFootprint hψP verticalFootprint).lower.modificationWindow ⊆ ch'.W
  verticalConfined' :
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) history P lowerFootprint hψP verticalFootprint
    ∀ d ∈ H'.vertical, ∀ c, c ∉ ch'.W → d.1.1 c = H'.lower.finalState.1 c
  leftCopy : z.history = interfaceCopyHistory ch history lowerConfined verticalConfined
  rightCopy : z'.history = interfaceCopyHistory ch'
    (interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) history P lowerFootprint hψP verticalFootprint) lowerConfined' verticalConfined'
  verticalBuffer : ∀ e : ↥history.vertical,
    ∀ x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 history.lower.finalState.1),
      ∀ y, sqStarDist x y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2
  lowerGeometry :
    let h := planarHistory_localize φ ch.W hφ ⟨history.lower, lowerConfined⟩
    let h' := planarHistory_localize ψ ch'.W hψ
      ⟨(interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) history P lowerFootprint hψP verticalFootprint).lower, lowerConfined'⟩
    Nonempty (PlanarHistoryFootprintEmbedding n a b 0 (ch.W : Set Cube) h.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 φ.1)) ∧
    Nonempty (PlanarHistoryFootprintEmbedding n a b 1 (ch.W : Set Cube) h.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h.intermediate.1)) ∧
    Nonempty (PlanarHistoryFootprintEmbedding n' a' b' 0 (ch'.W : Set Cube) h'.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 ψ.1)) ∧
    Nonempty (PlanarHistoryFootprintEmbedding n' a' b' 1 (ch'.W : Set Cube) h'.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h'.intermediate.1)) ∧
    (∀ d, ∀ q ∈ h.innerFootprint d, q.1.1 ∈ ch.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch.T) ∧
    (∀ d, ∀ q ∈ h'.innerFootprint d, q.1.1 ∈ ch'.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch'.T) ∧
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) h.footprint ∧
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) h'.footprint ∧
    (∀ C, ∀ t ∈ h.componentTiles ch.W.finite_toSet C, periodDistance true (triangleCenter t.1) o ≤ r) ∧
    ∀ C, ∀ t ∈ h'.componentTiles ch'.W.finite_toSet C, periodDistance true (triangleCenter t.1) o ≤ r

/-- The deterministic stacks for the two copied families are images of one
planar stack supported on the common embedded reference patch. -/
theorem interfaceFamilyStack_transport_of_chart_swap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (o : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (hn : 6 * r + 4 < (n : ℝ)) (hn' : 6 * r + 4 < (n' : ℝ))
    (paired : ∀ z ∈ B, ∃ z' ∈ B', Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z z'))
    (paired' : ∀ z' ∈ B', ∃ z ∈ B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z z'))
    (L R : ℝ) (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1)
    (hQψ : (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)))
    (hinj' : Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)))
    (hP : SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)))
    (hball : tilingClosure (surfacePlaquetteImage φ.1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) R) ⊆
        (Q : Set (HexVertex × HexVertex)))
    (U : Set (HexVertex × HexVertex)) (hU : U ⊆ (Q : Set (HexVertex × HexVertex)))
    (hbase : (familyTiles B : Set (PeriodicTile n a b)) = projectPeriodicTile n a b '' U)
    (hbase' : (familyTiles B' : Set (PeriodicTile n' a' b')) = projectPeriodicTile n' a' b' '' U) :
    ∃ W ⊆ (Q : Set (HexVertex × HexVertex)),
      periodicStackEnlargement n a b (surfacePlaquetteImage φ.1)
        (familyTiles B) (fun i : ↥(familyPieces B) => i.1) L R =
          projectPeriodicTile n a b '' W ∧
      periodicStackEnlargement n' a' b' (surfacePlaquetteImage ψ.1)
        (familyTiles B') (fun i : ↥(familyPieces B') => i.1) L R =
          projectPeriodicTile n' a' b' '' W := by
  have tube (K : StraightRow) (hKP : (K.tiles : Set (HexVertex × HexVertex)) ⊆
      SosLocalPlanarHistory.faceTile '' P) :
      straightTube (surfacePlaquetteImage φ.1) K R ⊆ (Q : Set (HexVertex × HexVertex)) := by
    intro e he
    apply hball
    change e ∈ tilingClosure (surfacePlaquetteImage φ.1)
      (triangularBallUnion (lozengeCenter '' (K.tiles : Set (HexVertex × HexVertex))) R) at he
    refine ⟨he.1, lt_of_lt_of_le he.2 ?_⟩
    unfold diagonalArea
    have hs : triangularBallUnion (lozengeCenter '' (K.tiles : Set (HexVertex × HexVertex))) R ⊆
        triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) R := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨y, Set.image_mono hKP hy, hxy⟩
    gcongr
  let Match := fun J J' : StraightRow => ∃ K : StraightRow,
    J.tiles.image (projectPeriodicTile n a b) = K.tiles.image (projectPeriodicTile n a b) ∧
    J'.tiles.image (projectPeriodicTile n' a' b') = K.tiles.image (projectPeriodicTile n' a' b') ∧
    rowClass J = rowClass J' ∧ (K.tiles : Set (HexVertex × HexVertex)) ⊆ (Q : Set (HexVertex × HexVertex)) ∧
    straightTube (surfacePlaquetteImage φ.1) K R ⊆ (Q : Set (HexVertex × HexVertex))
  have atom (z : ↥B) (z' : ↥B') (H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 z'.1) :
      (∀ J, Sum.inr J ∈ atomPieces z.1 → L ≤ (J.length : ℝ) →
        ∃ J', Sum.inr J' ∈ familyPieces B' ∧ L ≤ (J'.length : ℝ) ∧ Match J J') ∧
      (∀ J', Sum.inr J' ∈ atomPieces z'.1 → L ≤ (J'.length : ℝ) →
        ∃ J, Sum.inr J ∈ familyPieces B ∧ L ≤ (J.length : ℝ) ∧ Match J J') := by
    obtain ⟨⟨G₀⟩, ⟨G₁⟩, ⟨G₀'⟩, ⟨G₁'⟩, hf, hf', hi, hi', hb, hb'⟩ := H.lowerGeometry
    obtain ⟨forward, backward⟩ := familyPieces_swap_atom_rows_of_ball_of_buffer
      ch ch' H.history P H.lowerFootprint hψP H.verticalFootprint H.lowerConfined H.verticalConfined
      H.lowerConfined' H.verticalConfined' B B' z.1 z.2 z'.1 z'.2 H.leftCopy H.rightCopy
      H.verticalBuffer G₀ G₁ G₀' G₁' hf hf' hi hi' o r hr hb hb' hn hn'
    constructor
    · intro J hJ hL
      obtain ⟨J', hJ', K, he, he', hl, hc, _, _, hKP⟩ := forward J hJ
      refine ⟨J', hJ', hl ▸ hL, K, ?_, ?_, hc, hKP.trans hP, tube K hKP⟩
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => t ∈ F) he)
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n' a' b') => t ∈ F) he')
    · intro J' hJ' hL
      obtain ⟨J, hJ, K, he, he', hl, hc, _, _, hKP⟩ := backward J' hJ'
      refine ⟨J, hJ, hl.symm ▸ hL, K, ?_, ?_, hc, hKP.trans hP, tube K hKP⟩
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n a b) => t ∈ F) he)
      · ext t
        simpa only [projectedPieceTiles, Finset.mem_image] using
          Iff.of_eq (congrArg (fun F : Finset (PeriodicTile n' a' b') => t ∈ F) he')
  have hrows :
      (∀ J, Sum.inr J ∈ familyPieces B → L ≤ (J.length : ℝ) →
        ∃ J', Sum.inr J' ∈ familyPieces B' ∧ L ≤ (J'.length : ℝ) ∧ Match J J') ∧
      (∀ J', Sum.inr J' ∈ familyPieces B' → L ≤ (J'.length : ℝ) →
        ∃ J, Sum.inr J ∈ familyPieces B ∧ L ≤ (J.length : ℝ) ∧ Match J J') := by
    constructor
    · intro J hJ hL
      obtain ⟨z, hz, hj⟩ := (familyPieces_row_mem_iff B J).mp hJ
      obtain ⟨z', hz', ⟨H⟩⟩ := paired z hz
      exact (atom ⟨z, hz⟩ ⟨z', hz'⟩ H).1 J hj hL
    · intro J' hJ' hL
      obtain ⟨z', hz', hj'⟩ := (familyPieces_row_mem_iff B' J').mp hJ'
      obtain ⟨z, hz, ⟨H⟩⟩ := paired' z' hz'
      exact (atom ⟨z, hz⟩ ⟨z', hz'⟩ H).2 J' hj' hL
  obtain ⟨C, D, _, _, _, _, hW, hs, hs'⟩ :=
    interfaceFamilyStack_transport_of_matched_rows B B' L R Q hQφ hQψ
      hinj hinj' U hU hbase hbase' hrows
  exact ⟨(⋃ i : Fin 6, C (sixTubeClassPair i)) ∪ D, hW, hs, hs'⟩

end
end TiltedIsing.Impl.Interface
