-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservation

/-! # Actual observed groups under the chart swap

Combine the common witness enlargement of each expanded component with
the physical visibility test in the two diagonal charts (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Matched atom collections in two embedded charts have equivalent
observations of their actual witness-enlarged groups. The equivalence
retains every expanded component and every isolated atom. -/
theorem interfaceChartObservation_equiv_of_chart_swap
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
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M').1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    InterfaceAtomsCompatible B →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 →
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    P ⊆ A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A →
    ∀ (Z : Set HexVertex)
      (W : Finset (QuotientHexVertex (diagonalLattice n a b)))
      (W' : Finset (QuotientHexVertex (diagonalLattice n' a' b'))),
    (W : Set _) = quotientHex (diagonalLattice n a b) '' Z →
    (W' : Set _) = quotientHex (diagonalLattice n' a' b') '' Z →
    Set.InjOn (quotientHex (diagonalLattice n a b)) (projectedFootprintTriangleSupport A ∪ Z) →
    Set.InjOn (quotientHex (diagonalLattice n' a' b')) (projectedFootprintTriangleSupport A ∪ Z) →
    let obs := (interfacePerturbedRegroupedComponents B (interfaceWitnessEnlargement U β M)).filter
      (fun G => interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W (EnlargedGas.mixedFamilyPattern
        (interfaceWitnessEnlargement U β M) G))
    let obs' := (interfacePerturbedRegroupedComponents B' (interfaceWitnessEnlargement V β M')).filter
      (fun G => interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W' (EnlargedGas.mixedFamilyPattern
        (interfaceWitnessEnlargement V β M') G))
    ∃ (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
      (K : ↥obs ≃ ↥obs'),
      (∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1) ∧
      ∀ G D, D.1 ∈ G.1 ↔ (E D).1 ∈ (K G).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceExpandedComponents_enlargements_of_chart_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' M M' B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' Z W W' hW hW' ht ht' obs obs'
  obtain ⟨E, hE, hlifts⟩ := hβ₀ β hβ M M' B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA
  obtain ⟨K, hK⟩ := interfaceChartObservation_equiv_of_enlargement_lifts M M' B B'
    (interfaceWitnessEnlargement U β M) (interfaceWitnessEnlargement V β M')
    A Z W W' hW hW' hAi hAi' ht ht' E hlifts
  exact ⟨E, K, hE, hK⟩

/-- The common chart pairing gives a membership-preserving equivalence
of the observations recorded by the actual retained window histories. -/
theorem interfaceChartWindowObservation_equiv_of_chart_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (W₀ : Finset (InterfaceFaceOf n a b)) (W₀' : Finset (InterfaceFaceOf n' a' b'))
    (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargement U β M) W₀)
    (X' : InterfacePerturbedWindowHistories (interfaceWitnessEnlargement V β M') W₀'),
    let B := X.1.1
    let B' := X'.1.1
    ∀ (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 6 * r + 4 < (n : ℝ) → 6 * r + 4 < (n' : ℝ) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M).1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage (interfaceReferenceSurface M').1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    InterfaceAtomsCompatible B →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 →
    A ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    P ⊆ A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A →
    ∀ (Z : Set HexVertex)
      (W : Finset (QuotientHexVertex (diagonalLattice n a b)))
      (W' : Finset (QuotientHexVertex (diagonalLattice n' a' b'))),
    (W : Set _) = quotientHex (diagonalLattice n a b) '' Z →
    (W' : Set _) = quotientHex (diagonalLattice n' a' b') '' Z →
    Set.InjOn (quotientHex (diagonalLattice n a b)) (projectedFootprintTriangleSupport A ∪ Z) →
    Set.InjOn (quotientHex (diagonalLattice n' a' b')) (projectedFootprintTriangleSupport A ∪ Z) →
    let obs := interfacePerturbedWindowObservation (interfaceWitnessEnlargement U β M)
      (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W) X
    let obs' := interfacePerturbedWindowObservation (interfaceWitnessEnlargement V β M')
      (interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W') X'
    ∃ (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
      (K : ↥obs ≃ ↥obs'),
      (∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1) ∧
      ∀ G D, D.1 ∈ G.1 ↔ (E D).1 ∈ (K G).1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceChartObservation_equiv_of_chart_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' M M' W₀ W₀' X X' B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' Z W W' hW hW' ht ht' obs obs'
  exact hβ₀ β hβ M M' B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' Z W W' hW hW' ht ht'

end
end TiltedIsing.Impl.Interface
