-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartSwap
import TiltedIsing.Impl.Interface.InterfaceWitnessBranchLocality
import TiltedIsing.Impl.Interface.InterfaceFamilyChartExcess

/-! # From the common expanded face pattern to the actual witness enlargement

The expanded face pattern and its lozenge set are two presentations of
the same chart data. On that chart the deterministic stack comparison
gives the corresponding carried faces, and the existing periodic witness
theorem supplies existence and the six-class presentation on each side
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §4 [`sec:model-grassmann`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem familyTiles_eq_image_of_expanded_faces
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (F : Set OrientedReferenceFace) (hF : F ⊆ orientedReferenceFaces φ.1)
    (hpat : (familyPattern B : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F) :
    (familyTiles B : Set (PeriodicTile n a b)) =
      projectPeriodicTile n a b '' (SosLocalPlanarHistory.faceTile '' F) := by
  ext t
  simp only [Finset.mem_coe, familyTiles, familyTileFaces, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : s.1 ∈ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F := by
      rw [← hpat]
      exact hs
    obtain ⟨q, hq, hqs⟩ := hs'
    exact ⟨SosLocalPlanarHistory.faceTile q, ⟨q, hq, rfl⟩,
      (tileMap_eq_faceTile (hφ := hφ) s (hF hq) hqs).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    let s : SosStackCoverTile n a b φ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q, ⟨q, hF hq, rfl⟩⟩
    have hs : s.1 ∈ familyPattern B := by
      change s.1 ∈ (familyPattern B : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
      rw [hpat]
      exact ⟨q, hq, rfl⟩
    exact ⟨s, hs, tileMap_eq_faceTile (hφ := hφ) s (hF hq) rfl⟩

/-- In admissible charts, the actual witness enlargements of paired families are
the projections of one face set in the common chart. -/
theorem interfaceWitnessEnlargement_lift_of_chart_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 6 * r + 4 < (n : ℝ) → 6 * r + 4 < (n' : ℝ) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M').1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    ∀ (F : Set OrientedReferenceFace),
    F ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 →
    F ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1 →
    SosLocalPlanarHistory.faceTile '' F ⊆ (Q : Set (HexVertex × HexVertex)) →
    (familyPattern B : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
    (familyPattern B' : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    InterfaceAtomsCompatible B → InterfaceAtomsCompatible B' →
    ((honeycombTorus n a b).induce (interfaceQuotientPatternTriangles
      (familyPattern B : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b))))).Connected →
    ((honeycombTorus n' a' b').induce (interfaceQuotientPatternTriangles
      (familyPattern B' : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))))).Connected →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 →
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    F ⊆ A →
    ∃ E ⊆ A,
      (interfaceWitnessEnlargement U β M B : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' E ∧
      (interfaceWitnessEnlargement V β M' B' : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' E := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessAt_exists_iff_lowCost_of_admissible
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' M M' B B' ch ch' P hψP o r hr hn hn'
    e paired Q hQ hQ' hinj hinj' hP hball F hF hF' hFQ hpat hpat' hc hc' hconn hconn' hs hs'
    A hA hA' hQA hFA
  have hexcess := interfaceExpandedComponentExcess_eq_of_chart_swap M M' B B' ch ch'
    P hψP o r e paired
  have hb := familyTiles_eq_image_of_expanded_faces B F hF hpat
  have hb' := familyTiles_eq_image_of_expanded_faces B' F hF' hpat'
  have hcard : (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card := by
    rw [show interfaceExpandedComponentPattern M B = familyPattern B from rfl,
      show interfaceExpandedComponentPattern M' B' = familyPattern B' from rfl,
      ← familyTiles_card B, ← familyTiles_card B']
    apply ENat.natCast_inj.mp
    rw [← Set.encard_coe_eq_coe_finsetCard, ← Set.encard_coe_eq_coe_finsetCard, hb, hb',
      (hinj.mono hFQ).encard_image, (hinj'.mono hFQ).encard_image]
  have hl' := interfaceExpandedComponentLowCost_iff_of_card_excess_eq β M M' B B' hcard hexcess
  by_cases hl : InterfaceExpandedComponentLowCost β M B
  · obtain ⟨W, hW⟩ := (hβ₀ U β hβ M B hc hconn hs).mpr hl
    obtain ⟨W', hW'⟩ := (hβ₀ V β hβ M' B' hc' hconn' hs').mpr (hl'.mp hl)
    obtain ⟨S, hSQ, hstack, hstack'⟩ :=
      interfaceFamilyStack_transport_of_chart_swap ch ch' B B' P hψP o r hr hn hn'
        (fun z hz => ⟨(e ⟨z, hz⟩).1, (e ⟨z, hz⟩).2, paired ⟨z, hz⟩⟩)
        (by
          intro z' hz'
          obtain ⟨z, he⟩ := e.surjective ⟨z', hz'⟩
          refine ⟨z.1, z.2, ?_⟩
          simpa only [he] using paired z)
        (historyLength β) (historyRadius β) Q hQ hQ' hinj hinj' hP hball
        (SosLocalPlanarHistory.faceTile '' F) hFQ hb hb'
    let T := {q ∈ A | SosLocalPlanarHistory.faceTile q ∈ S}
    have hcarry := interfaceCarriedFaces_eq_image_of_stack (sosPhysicalImageReference_monotone M)
      A hA S (hSQ.trans hQA) W (hW.2.1.construction.trans hstack)
    have hcarry' := interfaceCarriedFaces_eq_image_of_stack (sosPhysicalImageReference_monotone M')
      A hA' S (hSQ.trans hQA) W' (hW'.2.1.construction.trans hstack')
    refine ⟨F ∪ T, Set.union_subset hFA (fun _ h => h.1), ?_, ?_⟩
    · ext q
      rw [Finset.mem_coe, interfaceWitnessEnlargement_mem_iff_of_witness U β M B hW q, Set.image_union]
      change q ∈ (familyPattern B : Set _) ∨ q ∈ {q |
        q ∈ interfacePositiveBudgetReferencePatch n a b (interfaceReferenceSurface M) ∧
          InterfaceFaceCarriedBy (periodicTilePattern n a b W) q} ↔ _
      rw [hpat, hcarry, Set.mem_union]
    · ext q
      rw [Finset.mem_coe, interfaceWitnessEnlargement_mem_iff_of_witness V β M' B' hW' q, Set.image_union]
      change q ∈ (familyPattern B' : Set _) ∨ q ∈ {q |
        q ∈ interfacePositiveBudgetReferencePatch n' a' b' (interfaceReferenceSurface M') ∧
          InterfaceFaceCarriedBy (periodicTilePattern n' a' b' W') q} ↔ _
      rw [hpat', hcarry', Set.mem_union]
  · have hnW : ¬ ∃ W, InterfaceWitnessAt U β M B W := fun h => hl (h.choose_spec.1)
    have hnW' : ¬ ∃ W, InterfaceWitnessAt V β M' B' W := fun h => hl (hl'.mpr h.choose_spec.1)
    refine ⟨F, hFA, ?_, ?_⟩
    · rw [interfaceWitnessEnlargement, dite_eq_right hnW]
      exact hpat
    · rw [interfaceWitnessEnlargement, dite_eq_right hnW']
      exact hpat'

end
end TiltedIsing.Impl.Interface
