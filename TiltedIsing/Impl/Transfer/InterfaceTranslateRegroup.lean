-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateIsolated
public import TiltedIsing.Impl.Transfer.InterfaceTranslateInjective
public import TiltedIsing.Impl.Interface.InterfaceTranslateExpandedHistory
public import TiltedIsing.Impl.Interface.InterfaceTranslateQuotient
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping

/-! # Translation of expanded patterns and their overlap components -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Quotient expanded patterns translate with their atoms. -/
theorem interfacePerturbedExpandedPattern_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0) :
    interfacePerturbedExpandedPattern (interfaceAtomTr (hφ0' := hφ0') u hφ G) =
      (interfacePerturbedExpandedPattern G).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  apply Finset.coe_injective
  simp only [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset, Finset.coe_map]
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceExpandedFootprint (interfaceTranslateHistory (hφ0' := hφ0') u hφ G.history)
        ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ G.history).connectedComponentEquiv G.component) = _
  rw [interfaceExpandedFootprint_translate]
  ext q
  simp only [Set.mem_image]
  constructor
  · rintro ⟨r, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, (quotientOrientedFace_shift _ u s).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨orientedFaceShift u s, ⟨s, hs, rfl⟩, quotientOrientedFace_shift _ u s⟩

/-- Expanded-overlap components are carried by the atom translation. -/
theorem interfacePerturbedExpandedComponents_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (S : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0)) :
    let e : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0 ↪
        @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ' hφ0' :=
      ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
    interfacePerturbedExpandedComponents (S.map e) =
      (interfacePerturbedExpandedComponents S).map (Finset.mapEmbedding e).toEmbedding := by
  dsimp only
  apply interfacePerturbedMixedComponents_map_of_overlap
  intro a ha b hb
  change Disjoint (interfacePerturbedExpandedPattern (interfaceAtomTr (hφ0' := hφ0') u hφ a))
    (interfacePerturbedExpandedPattern (interfaceAtomTr (hφ0' := hφ0') u hφ b)) ↔ _
  rw [interfacePerturbedExpandedPattern_translate, interfacePerturbedExpandedPattern_translate]
  exact Finset.disjoint_map _

/-! ## Statement
Source: Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`], expanded footprints and their overlap
components. `interfacePerturbedExpandedPattern_translate` translates each quotient footprint;
`interfacePerturbedExpandedComponents_translate` translates the corresponding finite partition.
The vector `u` is arbitrary and `hφ` identifies the translated reference. No constants or extra
hypotheses. -/

end
end TiltedIsing.Impl.Transfer
