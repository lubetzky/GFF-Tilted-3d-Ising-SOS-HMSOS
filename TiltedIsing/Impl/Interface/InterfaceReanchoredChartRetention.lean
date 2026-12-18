-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartCanonicalAtoms
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartCutoff
public import TiltedIsing.Impl.Interface.InterfacePlanarWindowClass
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedRegrouped

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartCutoff

/-! # The canonical atom cutoff for the planar window class

The copied history is retained exactly when its canonical isolated atoms
pass the actual regrouped cutoff (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The canonical atom collection passes the regrouped cutoff exactly when
the copied planar history is retained. -/
theorem interfacePlanarWindowClass_iff_regrouped_cutoff
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (hcover : ∀ B, EnlargedGas.mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (InterfaceFaceOf n a b))
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) (hH : H.ConfinedTo ch.W) :
    H ∈ InterfacePlanarWindowClass ch enlarge W ↔
      interfacePerturbedRegroupedWindowContains interfacePerturbedExpandedPattern enlarge W
        (interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2)) := by
  let X := interfaceCopyHistory ch H hH.1 hH.2
  let E := interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W
  constructor
  · rintro ⟨hK, S, hS⟩
    have hX : (E S.1).1 = X := hS
    have hats : interfaceHistoryAtoms (E S.1).1 = S.1.1 :=
      congrArg Subtype.val (E.left_inv S.1)
    change interfacePerturbedRegroupedWindowContains interfacePerturbedExpandedPattern enlarge W
      (interfaceHistoryAtoms X)
    rw [← hX, hats]
    simpa only [interfacePerturbedRegroupedWindowContains, interfacePerturbedRegroupedComponents,
      interfacePerturbedExpandedComponents, EnlargedGas.mixedFamilyPattern,
      Finset.subset_iff, Finset.mem_biUnion] using S.2
  · intro h
    have hcut : ∀ G ∈ interfacePerturbedRegroupedComponents (interfaceHistoryAtoms X) enlarge,
        EnlargedGas.mixedFamilyPattern enlarge G ⊆ W := by
      simpa only [interfacePerturbedRegroupedWindowContains, interfacePerturbedRegroupedComponents,
        interfacePerturbedExpandedComponents, EnlargedGas.mixedFamilyPattern,
        Finset.subset_iff, Finset.mem_biUnion] using h
    have hX : X.FootprintsIn (W : Set _) := by
      intro C
      let z := interfaceBudgetIsolatedGroup X C
      have hz : z ∈ interfaceHistoryAtoms X :=
        Finset.mem_image_of_mem _ (mem_interfaceBudgetBaseComponents X C)
      obtain ⟨G, hG, hzG⟩ := interfaceHistoryAtoms_mem_group enlarge X z hz
      have hsub := interfacePerturbedRegrouped_oldFootprint_subset_of_enlargement enlarge hcover G z hzG
      have hexpand : (EnlargedGas.mixedFamilyPattern enlarge G : Set (InterfaceFaceOf n a b)) ⊆ (W : Set (InterfaceFaceOf n a b)) := by
        intro q hq
        exact hcut G hG hq
      have hzW := hsub.trans hexpand
      unfold interfaceBudgetComponentProjectedFootprint at hzW
      rw [show interfaceProposedGroupFootprint z = (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
        from interfaceBudgetIsolatedGroup_footprint_eq_component X C] at hzW
      exact hzW
    let S := E.symm ⟨X, hX⟩
    refine ⟨hH, ⟨S, ?_⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩
    have hS : S.1 = interfaceHistoryAtoms X := rfl
    rw [hS]
    exact hcut

/-- Retention of the two complete copied histories agrees under the
actual atom pairing and common embedded witness patches. -/
theorem interfacePlanarWindowClass_iff_of_reference_swap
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
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference
        φ hφ))
      (hP₀ : ∀ d, H.lower.assignedFootprint d ⊆ P)
      (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
      (hH : H.ConfinedTo ch.W),
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference
      ψ hψ) H P hP₀ hψP hD
    ∀ (_hH' : H'.ConfinedTo ch'.W),
    B = interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2) →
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
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces φ.1 →
    A ⊆ orientedReferenceFaces ψ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    P ⊆ A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A →
    ∀ (F : Set OrientedReferenceFace), F ⊆ A →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
    (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
    (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    (H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargementAtReference (φ := φ) U β) W ↔
      H' ∈ InterfacePlanarWindowClass ch' (interfaceWitnessEnlargementAtReference (φ := ψ) V β) W') := by
  obtain ⟨β₀, hβ₀⟩ := interfaceChartRegroupedWindowContains_iff_of_reference_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ B B' ch ch' P hψP o r hr hn hn'
    H hP₀ hD hH H' hH' hB e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' F hFA W W' hW hW'
  subst B
  have hB' : interfaceHistoryAtoms (interfaceCopyHistory ch' H' hH'.1 hH'.2) = B' :=
    interfaceCopyHistory_atoms_eq_of_chart_swap ch ch' H P hP₀ hψP hD hH o r hH' B' e paired hi'
  have hc : InterfaceAtomsCompatible (interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2)) :=
    (interfaceBudgetDecomposeCollection _ _ (interfacePositiveBudget_historyFootprintsInReference
      (interfaceCopyHistory ch H hH.1 hH.2))).2.2
  rw [interfacePlanarWindowClass_iff_regrouped_cutoff ch _ (interfaceWitnessEnlargementAtReference_cover U β) W H hH,
    interfacePlanarWindowClass_iff_regrouped_cutoff ch' _ (interfaceWitnessEnlargementAtReference_cover V β) W' H' hH', hB']
  exact hβ₀ β hβ φ hφ ψ hψ _ B' ch ch' P hψP o r hr hn hn' e paired hclosed Q hQ hQ' hQinj hQinj'
    hP hball hc hi hi' hs hs' A hA hA' hQA hPA hAi hAi' F hFA W W' hW hW'

end
end TiltedIsing.Impl.Interface
