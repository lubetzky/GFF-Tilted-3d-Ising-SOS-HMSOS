-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartComponents
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartWindow

/-! # The final cutoff for actual matched collections

At §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], a complete collection is retained when the final
enlarged groups stay in the window. For collections matched in a common
embedded chart, the original cutoff agrees as soon as the common
expanded and tube patches and witness regime apply. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The actual regrouped window test agrees for paired collections in
the embedded common window. -/
theorem interfaceChartRegroupedWindowContains_iff_of_reference_swap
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
    (interfacePerturbedRegroupedWindowContains interfacePerturbedExpandedPattern
        (interfaceWitnessEnlargementAtReference (φ := φ) U β) W B ↔
      interfacePerturbedRegroupedWindowContains interfacePerturbedExpandedPattern
        (interfaceWitnessEnlargementAtReference (φ := ψ) V β) W' B') := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessEnlargementAtReference_lift_of_chart_closure U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA hAi hAi' F hFA W W' hW hW'
  obtain ⟨E, hE⟩ := interfaceExpandedComponents_equiv_of_chart_swap e paired hclosed hi hi'
  have sub (D : ↥(interfacePerturbedExpandedComponents B)) : D.1 ⊆ B := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp D.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  have sub' (D : ↥(interfacePerturbedExpandedComponents B')) : D.1 ⊆ B' := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp D.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  have blocks (D : ↥(interfacePerturbedExpandedComponents B)) :
      interfaceWitnessEnlargementAtReference (φ := φ) U β D.1 ⊆ W ↔
        interfaceWitnessEnlargementAtReference (φ := ψ) V β (E D).1 ⊆ W' := by
    let inc : ↥D.1 → ↥B := fun z => ⟨z.1, sub D z.2⟩
    let mapped : ↥D.1 → ↥(E D).1 := fun z => ⟨(e (inc z)).1, (hE D (inc z)).mp z.2⟩
    have hsurj : Function.Surjective mapped := by
      intro z'
      obtain ⟨z, hz⟩ := e.surjective ⟨z'.1, sub' (E D) z'.2⟩
      have hz' : (e z).1 ∈ (E D).1 := by rw [hz]; exact z'.2
      have hzv : (e z).1 = z'.1 := congrArg Subtype.val hz
      exact ⟨⟨z.1, (hE D z).mpr hz'⟩, Subtype.ext hzv⟩
    have hinj : Function.Injective mapped := by
      intro z w hz
      have hv := congrArg (fun t : ↥(E D).1 => t.1) hz
      have he := e.injective (Subtype.ext (show (e (inc z)).1 = (e (inc w)).1 from hv) : e (inc z) = e (inc w))
      exact Subtype.ext (show (inc z).1 = (inc w).1 from congrArg Subtype.val he)
    let d := Equiv.ofBijective mapped ⟨hinj, hsurj⟩
    have hconn : ((EnlargedGas.overlapGraph (@interfacePerturbedExpandedPattern n a b
        φ hφ)).induce (D.1 : Set _)).Connected := by
      obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp D.2
      rw [← hC]
      exact EnlargedGas.mixedComponent_connected _ _ C
    obtain ⟨T, hTA, hT, hT'⟩ := hβ₀ β hβ φ hφ ψ hψ D.1 (E D).1 ch ch' P hψP o r hr hn hn'
      d (fun z => paired (inc z)) (fun z => hclosed (inc z)) Q hQ hQ' hQinj hQinj'
      hP hball (hc.mono (sub D)) hi hi' hconn hs hs' A hA hA' hQA hPA
    change (interfaceWitnessEnlargementAtReference (φ := φ) U β D.1 : Set (InterfaceFaceOf n a b)) ⊆
      (W : Set (InterfaceFaceOf n a b)) ↔
      (interfaceWitnessEnlargementAtReference (φ := ψ) V β (E D).1 : Set (InterfaceFaceOf n' a' b')) ⊆
        (W' : Set (InterfaceFaceOf n' a' b'))
    rw [hT, hT', hW, hW']
    have cutoff {X : Type} (p : OrientedReferenceFace → X) (inj : Set.InjOn p A) :
        p '' T ⊆ p '' F ↔ T ⊆ F := by
      constructor
      · intro h t ht
        obtain ⟨f, hf, he⟩ := h ⟨t, ht, rfl⟩
        exact inj (hFA hf) (hTA ht) he ▸ hf
      · exact Set.image_mono
    exact (cutoff _ hAi).trans (cutoff _ hAi').symm
  rw [interfacePerturbedRegroupedWindowContains_iff_forall_enlargements,
    interfacePerturbedRegroupedWindowContains_iff_forall_enlargements]
  constructor
  · intro h D' hD'
    obtain ⟨D, hD⟩ := E.surjective ⟨D', hD'⟩
    have he := (blocks D).mp (h D.1 D.2)
    rwa [hD] at he
  · intro h D hD
    exact (blocks ⟨D, hD⟩).mpr (h _ (E ⟨D, hD⟩).2)

end
end TiltedIsing.Impl.Interface
