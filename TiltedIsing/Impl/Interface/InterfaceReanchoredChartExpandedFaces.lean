-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartSwap
import TiltedIsing.Impl.Interface.InterfaceWitnessBranchLocality
import TiltedIsing.Impl.Interface.InterfaceFamilyChartExcess

public import TiltedIsing.Impl.Interface.InterfaceReanchoredWitnessExistence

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
theorem interfaceWitnessEnlargementAtReference_lift_of_chart_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 6 * r + 4 < (n : ℝ) → 6 * r + 4 < (n' : ℝ) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage φ.1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    ∀ (F : Set OrientedReferenceFace),
    F ⊆ orientedReferenceFaces φ.1 →
    F ⊆ orientedReferenceFaces ψ.1 →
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
    A ⊆ orientedReferenceFaces φ.1 →
    A ⊆ orientedReferenceFaces ψ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    F ⊆ A →
    ∃ E ⊆ A,
      (interfaceWitnessEnlargementAtReference (φ := φ) U β B : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' E ∧
      (interfaceWitnessEnlargementAtReference (φ := ψ) V β B' : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' E := by
  obtain ⟨β₀, hβ₀⟩ := interface_witnessAt_exists_of_reference
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ B B' ch ch' P hψP o r hr hn hn'
    e paired Q hQ hQ' hinj hinj' hP hball F hF hF' hFQ hpat hpat' hc hc' hconn hconn' hs hs'
    A hA hA' hQA hFA
  have hexcess : (∑ z ∈ B, interfaceProposedGroupEnergy z) =
      ∑ z ∈ B', interfaceProposedGroupEnergy z := by
    rw [← Finset.sum_coe_sort B, ← Finset.sum_coe_sort B', ← e.sum_comp]
    exact Finset.sum_congr rfl (fun z _ => interfaceAtomChartSwap_energy (paired z).some)
  have hb := familyTiles_eq_image_of_expanded_faces B F hF hpat
  have hb' := familyTiles_eq_image_of_expanded_faces B' F hF' hpat'
  have hcard : (familyPattern B).card = (familyPattern B').card := by
    rw [← familyTiles_card B, ← familyTiles_card B']
    apply ENat.natCast_inj.mp
    rw [← Set.encard_coe_eq_coe_finsetCard, ← Set.encard_coe_eq_coe_finsetCard, hb, hb',
      (hinj.mono hFQ).encard_image, (hinj'.mono hFQ).encard_image]
  have hl' : interfaceHistoryBudget β * (∑ z ∈ B, interfaceProposedGroupEnergy z) < (familyPattern B).card ↔
      interfaceHistoryBudget β * (∑ z ∈ B', interfaceProposedGroupEnergy z) < (familyPattern B').card := by
    rw [hexcess, hcard]
  by_cases hl : interfaceHistoryBudget β * (∑ z ∈ B, interfaceProposedGroupEnergy z) < (familyPattern B).card
  · obtain ⟨W, hW⟩ := hβ₀ U β hβ φ hφ B hc hconn hs hl
    obtain ⟨W', hW'⟩ := hβ₀ V β hβ ψ hψ B' hc' hconn' hs' (hl'.mp hl)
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
    have hcarry := interfaceCarriedFaces_eq_image_of_stack hφ
      A hA S (hSQ.trans hQA) W (hW.2.1.construction.trans hstack)
    have hcarry' := interfaceCarriedFaces_eq_image_of_stack hψ
      A hA' S (hSQ.trans hQA) W' (hW'.2.1.construction.trans hstack')
    refine ⟨F ∪ T, Set.union_subset hFA (fun _ h => h.1), ?_, ?_⟩
    · ext q
      rw [Finset.mem_coe, interfaceWitnessEnlargementAtReference_mem_iff_of_witness hW q, Set.image_union]
      change q ∈ (familyPattern B : Set _) ∨ q ∈ {q |
        q ∈ interfacePositiveBudgetReferencePatch n a b φ ∧
          InterfaceFaceCarriedBy (periodicTilePattern n a b W) q} ↔ _
      rw [hpat, hcarry, Set.mem_union]
    · ext q
      rw [Finset.mem_coe, interfaceWitnessEnlargementAtReference_mem_iff_of_witness hW' q, Set.image_union]
      change q ∈ (familyPattern B' : Set _) ∨ q ∈ {q |
        q ∈ interfacePositiveBudgetReferencePatch n' a' b' ψ ∧
          InterfaceFaceCarriedBy (periodicTilePattern n' a' b' W') q} ↔ _
      rw [hpat', hcarry', Set.mem_union]
  · have hnW : ¬ ∃ W, InterfaceWitnessAtReference U β B W := fun h => hl (h.choose_spec.1)
    have hnW' : ¬ ∃ W, InterfaceWitnessAtReference V β B' W := fun h => hl (hl'.mpr h.choose_spec.1)
    refine ⟨F, hFA, ?_, ?_⟩
    · rw [interfaceWitnessEnlargementAtReference, dite_eq_right hnW]
      exact hpat
    · rw [interfaceWitnessEnlargementAtReference, dite_eq_right hnW']
      exact hpat'

end
end TiltedIsing.Impl.Interface
