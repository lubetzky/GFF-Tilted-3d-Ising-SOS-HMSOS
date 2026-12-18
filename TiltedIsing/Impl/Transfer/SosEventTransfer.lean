-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosCoefficientRgObligations
import TiltedIsing.Impl.Transfer.SosNativeSectorWeights
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgCompletion
import TiltedIsing.Impl.Transfer.SosPhysicalCoefficientRgWitnessEnvelope
import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference

/-! # The physical SOS witness event in the native coefficient-RG sector -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Sos Interface Transfer Filter
open scoped Classical

noncomputable section

local instance sosEventTileDecidableEq (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _

local instance sosEventMatchingsFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

section TileEdges

local instance sosEventVertexDecidableEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

private theorem sosDecodedTiles_subset_matching {n a b : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (P : Finset (PeriodicTile n a b))
    (hP : P ⊆ canonicalMatchingTiles M.1) :
    (periodicTilePattern n a b P : Set _) ⊆ M.1.subgraph.edgeSet := by
  intro edge hedge
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hedge)
  exact sosPeriodicTileEdge_mem_matching M.1 p (hP hp)

private theorem sosMatchingTiles_of_witnessEdges {n a b : ℕ+}
    (M : RootingVolumeTorusTiling n a b)
    (A : Finset (Sym2 (QuotientHexVertex (diagonalLattice n a b))))
    (hA : (A : Set _) ⊆ M.1.subgraph.edgeSet) :
    ∃ P : Finset (PeriodicTile n a b),
      P ⊆ canonicalMatchingTiles M.1 ∧ periodicTilePattern n a b P = A := by
  let P := (canonicalMatchingTiles M.1).filter (fun p => periodicTileEdge n a b p ∈ A)
  refine ⟨P, Finset.filter_subset _ _, ?_⟩
  ext edge
  constructor
  · intro hedge
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hedge
    exact (Finset.mem_filter.mp hp).2
  · intro hedge
    let R := physicalFootprintReference (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)
    have href := hA (Finset.mem_coe.mpr hedge)
    rw [← sosPhysicalImageReference_edges M] at href
    obtain ⟨bEdge, hbEdge, he⟩ := href
    have hp := referenceTiles_subset_canonicalMatching R (Set.mem_image_of_mem _ hbEdge)
    rw [sosPhysicalImageReference_descend M] at hp
    have hEdge := (periodicTileEdge_project n a b bEdge
      ((monotoneSurface_isPerfectMatching R.spin R.monotone R.ends).2.1 bEdge hbEdge)).trans he
    exact Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨hp, hEdge.symm ▸ hedge⟩, hEdge⟩

end TileEdges

private theorem sosReferenceWitnessEvent_iff_marked
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (W : RGMarkedEnvelopeBounds F)
    {n a b : ℕ+} (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (hbudget : historyBudget β ≤ F.fatSize β)
    (hmarked : ∀ Q : RGTorusPattern T,
      Q ∈ W.marked β ξ T hT ↔
        periodicTilePattern n a b (hmsosRgPattern T n a b hL Q.1) ∈
          sosMarkedInput_sixClassFamily_node β n a b)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RootingVolumeTorusTiling n a b) :
    interactingWitnessEvent (W.marked β ξ T hT) x s
        (coefficientRgPhysicalSectorEquiv n a b hL M).1.1 ↔
      sosReferenceWitnessEvent β n a b (rgQuotientVertexEquiv hL x) s M.1.subgraph.edgeSet := by
  let e := coefficientRgPhysicalSectorEquiv n a b hL
  let decode (Q : RGTorusPattern T) := periodicTilePattern n a b (hmsosRgPattern T n a b hL Q.1)
  have hM : coefficientRgPhysicalMatchingEquiv n a b hL (e M).1 = M.1 :=
    (coefficientRgPhysicalMatchingEquiv n a b hL).apply_symm_apply M.1
  have hroot (Q : RGTorusPattern T) :
      x ∈ rgTorusPatternSupport Q ↔ ∃ edge ∈ decode Q, rgQuotientVertexEquiv hL x ∈ edge := by
    have hsupport :
        rgQuotientVertexEquiv hL x ∈ TorusPatterns.lozengePatternSupport (decode Q) ↔
          x ∈ rgTorusPatternSupport Q := by
      let vertexDecidableEq : DecidableEq (QuotientHexVertex (diagonalLattice n a b)) :=
        Classical.decEq _
      dsimp only [decode]
      rw [periodicTilePattern_support, hmsosRgPattern_support]
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
        rwa [(rgQuotientVertexEquiv hL).injective he] at hy
      · intro h
        exact Finset.mem_image.mpr ⟨x, h, rfl⟩
    simpa only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion, Sym2.mem_toFinset]
      using hsupport.symm
  have hcard (Q : RGTorusPattern T) : (decode Q).card = rgTorusPatternSize Q :=
    (periodicTilePattern_card_black (hmsosRgPattern_black T n a b hL Q.1)).trans
      (hmsosRgPattern_card T n a b hL Q.1)
  constructor
  · rintro ⟨Q, hQ, hx, hs, hsub⟩
    have ht : hmsosRgPattern T n a b hL Q.1 ⊆ canonicalMatchingTiles M.1 := by
      rw [← hM, ← coefficientRgPhysicalMatching_tiles n a b hL (e M).1]
      exact Finset.image_subset_image hsub
    have hsize : historyBudget β ≤ ((decode Q).card : ℝ) := by
      rw [hcard]
      exact hbudget.trans (W.marked_size β hβ ξ hξ T hT Q hQ)
    refine ⟨decode Q, ⟨hsize, ((hmarked Q).mp hQ).2⟩, (hroot Q).mp hx, ?_, ?_⟩
    · rwa [hcard]
    · exact sosDecodedTiles_subset_matching M _ ht
  · rintro ⟨A, hA, hx, hs, hsub⟩
    obtain ⟨P, hPsub, hPA⟩ := sosMatchingTiles_of_witnessEdges M A hsub
    have hconn : ((honeycombTorus n a b).induce
        (periodicPatternSupport n a b P : Set _)).Connected := by
      rw [← periodicTilePattern_support, hPA]
      obtain ⟨_, root, presentation, he, _⟩ := hA
      exact he ▸ presentation.connected
    have hP : P ∈ canonicalCompletionPatterns M.1 := by
      simpa only [canonicalCompletionPatterns, Finset.mem_filter, Finset.mem_powerset]
        using And.intro hPsub hconn
    rw [← hM] at hP
    obtain ⟨Q, hQ, he⟩ := (coefficientRgPhysicalPattern_mem_iff hL (e M).1 _).mp hP
    have hQA : decode Q = A := by
      unfold decode
      rw [he, hPA]
    refine ⟨Q, (hmarked Q).mpr ?_, (hroot Q).mpr ?_, ?_, hQ⟩
    · change decode Q ∈ sosMarkedInput_sixClassFamily_node β n a b
      rwa [hQA]
    · rwa [hQA]
    · rwa [← hcard, hQA]

/-- Comparison of the physical SOS reference witness probability with the marked
sector event for the same native presentation. -/
theorem sosEventTransfer : ∀ K hK (P : SosMarked K hK), SosEventTransfer P := by
  intro K hK P
  unfold SosEventTransfer
  filter_upwards [sosNativeSectorWeight P.native, P.actual, P.budget] with β
    ⟨Nw, hw⟩ ⟨Nm, hm⟩ hbudget
  intro hb
  refine ⟨max Nw Nm, ?_⟩
  intro n a b hn hx hd F T ht hL hk x s _hs
  have hξ := coefficientRgSlopeMemSlice P.native.1 hx β
  have hcounts : coefficientRgDiagonalCounts n a b = physicalTorusOrientationCounts n a b := by
    funext i
    fin_cases i <;> rfl
  have hk' : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b :=
    hcounts ▸ hk
  let y := (rgQuotientVertexEquiv hL).symm x
  have heq := sosInteractingWitnessProbability_eq_coefficientRgEventMass_of_envelopeBounds
    F hb hξ T ht (P.marked.slice β) n a b hL y s hk'
    (hw n a b ((le_max_left _ _).trans hn) hd _)
    (sosReferenceWitnessEvent_iff_marked hb hξ ht (P.marked.slice β) hL hbudget
      (hm n a b ((le_max_right _ _).trans hn) hx hd) y s)
  have hroot : rgQuotientVertexEquiv hL y = x := (rgQuotientVertexEquiv hL).apply_symm_apply x
  have hlaw : coefficientRgSectorLaw F hb hξ T ht _ hk' =
      coefficientRgSectorLaw F hb hξ T ht _ hk := by
    let Sector := {k // ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = k}
    have he : (⟨physicalTorusOrientationCounts n a b, hk'⟩ : Sector) =
        ⟨coefficientRgDiagonalCounts n a b, hk⟩ := Subtype.ext hcounts.symm
    exact congrArg (fun k : Sector => coefficientRgSectorLaw F hb hξ T ht k.1 k.2) he
  rw [hroot, hlaw] at heq
  exact heq.le

end
end TiltedIsing.Impl.RG.Weak51
end
