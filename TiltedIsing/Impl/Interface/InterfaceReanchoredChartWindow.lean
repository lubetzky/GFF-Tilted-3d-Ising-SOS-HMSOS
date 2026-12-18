-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartCompatibility
import TiltedIsing.Impl.Interface.InterfaceMarkedInputsGroups

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartExpandedFaces

/-! # Witness enlargement on the common physical window

Statement (conditional chart transport, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §4 [`sec:model-grassmann`]).
The atom bijection is induced by the actual copy and reference swap.
Take a common physical face patch containing the planar expanded
footprints, with a common tiling patch containing its radius enlargement.
In the periodic witness regime, both actual `interfaceWitnessEnlargement`
sets then have one lift inside the shared reference face patch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem familyPattern_commonLift_of_chart_swap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (o : DiagonalPoint) (r : ℝ) (e : ↥B ≃ ↥B')
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (hclosed : ∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) :
    ∃ F ⊆ P, F ⊆ orientedReferenceFaces φ.1 ∧
      (familyPattern B : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b))) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F ∧
      (familyPattern B' : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n' a' b'))) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F := by
  let H (z : ↥B) := Classical.choice (paired z)
  let F (z : ↥B) := interfacePlanarExpandedAtomFaces (H z).history
  have hFz (z : ↥B) : F z ⊆ P := hclosed z (H z)
  have hproj (z : ↥B) := interfaceAtomChartSwap_expanded_orbits_of_common_faces (H z)
    ((hFz z).trans hψP)
  refine ⟨⋃ z, F z, Set.iUnion_subset hFz, Set.iUnion_subset (fun _ _ hf => hf.1), ?_, ?_⟩
  · rw [Set.image_iUnion]
    ext q
    simp only [Set.mem_iUnion, Finset.mem_coe, familyPattern, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨z, hz, hq⟩
      exact ⟨⟨z, hz⟩, (Set.ext_iff.mp (hproj ⟨z, hz⟩).1 q).mp hq⟩
    · rintro ⟨z, hq⟩
      exact ⟨z.1, z.2, (Set.ext_iff.mp (hproj z).1 q).mpr hq⟩
  · rw [Set.image_iUnion]
    ext q
    simp only [Set.mem_iUnion, Finset.mem_coe, familyPattern, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨z', hz', hq⟩
      obtain ⟨z, he⟩ := e.surjective ⟨z', hz'⟩
      refine ⟨z, (Set.ext_iff.mp (hproj z).2 q).mp ?_⟩
      change q ∈ interfacePerturbedExpandedPattern (e z).1
      rwa [he]
    · rintro ⟨z, hq⟩
      exact ⟨(e z).1, (e z).2, (Set.ext_iff.mp (hproj z).2 q).mpr hq⟩

/-- The physical witness enlargements of actual paired families have one
lift when the expanded faces and tubes close in the common chart. -/
theorem interfaceWitnessEnlargementAtReference_lift_of_chart_closure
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
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage φ.1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    InterfaceAtomsCompatible B →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    ((EnlargedGas.overlapGraph
      (@interfacePerturbedExpandedPattern n a b φ
        hφ)).induce (B : Set _)).Connected →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces φ.1 →
    A ⊆ orientedReferenceFaces ψ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    P ⊆ A →
    ∃ E ⊆ A,
      (interfaceWitnessEnlargementAtReference (φ := φ) U β B : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' E ∧
      (interfaceWitnessEnlargementAtReference (φ := ψ) V β B' : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' E := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessEnlargementAtReference_lift_of_chart_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hinj hinj' hP hball hc hface_inj hface_inj' hconn hs hs' A hA hA' hQA hPA
  obtain ⟨F, hFP, hF, hpat, hpat'⟩ :=
    familyPattern_commonLift_of_chart_swap ch ch' B B' P hψP o r e paired hclosed
  obtain ⟨g, _⟩ := interfaceExpandedOverlapGraph_iso_of_chart_swap e paired hclosed hface_inj hface_inj'
  have hconn' := g.connected_iff.mp hconn
  have hconnected := interfaceFaceFootprint_biUnion_connected B interfacePerturbedExpandedPattern
    (fun z _ => interfaceExpandedPattern_footprint_connected z) hconn
  have hconnected' := interfaceFaceFootprint_biUnion_connected B' interfacePerturbedExpandedPattern
    (fun z _ => interfaceExpandedPattern_footprint_connected z) hconn'
  exact hβ₀ β hβ φ hφ ψ hψ B B' ch ch' P hψP o r hr hn hn' e paired
    Q hQ hQ' hinj hinj' hP hball F hF (hFP.trans hψP) ((Set.image_mono hFP).trans hP)
    hpat hpat' hc (hc.of_chart_swap e paired hface_inj')
    (by
      rw [← interfaceFaceFootprint_coe (familyPattern B)]
      exact hconnected)
    (by
      rw [← interfaceFaceFootprint_coe (familyPattern B')]
      exact hconnected') hs hs' A hA hA' hQA (hFP.trans hPA)

end
end TiltedIsing.Impl.Interface
