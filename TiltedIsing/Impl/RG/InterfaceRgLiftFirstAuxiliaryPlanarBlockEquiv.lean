-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseWindow
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarNormalized

/-! # Equivalence of actual normalized blocks with an embedded planar lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

private theorem expandedWindow_of_readout (P : TorusPartialMatching Λ) (root : P.liftSupport)
    {φ : PlanarFootprintReference} {H : InterfaceFinitePlanarHistory φ}
    {X : AuxiliaryInterfaceHistory S}
    (e : auxiliaryLiftFirstPlanarExpandedGraph H ≃g overlapGraph (auxiliaryLiftFirstExpandedFootprint X))
    (h : ∀ C, AuxiliaryLiftFirstPlanarFaceReadout G (P.liftComponent root)
      (auxiliaryLiftFirstPlanarExpandedComponent H C)
      (cylLiftFirstInterfaceExpandedFootprint X.history (e C))) :
    ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root := by
  rintro C v ⟨f, hf, hv⟩
  exact (h C).2 f hf v ((mem_projectedPlaquetteTriangles_iff _ _).mpr hv)

-- Statement (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On a fixed proper continuation of the embedded sheet, normalized
-- cylindrical blocks in the pattern and normalized planar blocks in
-- its lift are in bijection. The bijection identifies the exact stage
-- spin differences and the expanded footprint of every base component.
theorem auxiliaryLiftFirst_planarNormalizedBlock_equiv_of_reference_agreement
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c) :
    let W := P.liftComponent root
    let CylBlocks := {X : AuxiliaryLiftFirstNormalizedBlock S // auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}
    let PlanarBlocks := {H : AuxiliaryLiftFirstPlanarNormalizedBlock φ //
      ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H.val C) ⊆ W}
    ∃ e : CylBlocks ≃ PlanarBlocks,
      ∀ X : CylBlocks, AuxiliaryLiftFirstPlanarHistorySupport X.val.val W (e X).val.val ∧
        ∃ I : auxiliaryLiftFirstPlanarExpandedGraph (e X).val.val ≃g overlapGraph
            (auxiliaryLiftFirstExpandedFootprint X.val.val),
          ∀ C, AuxiliaryLiftFirstPlanarFaceReadout G W
            (auxiliaryLiftFirstPlanarExpandedComponent (e X).val.val C)
            (cylLiftFirstInterfaceExpandedFootprint X.val.val.history (I C)) := by
  intro W CylBlocks PlanarBlocks
  obtain ⟨embed, hEmbed⟩ := auxiliaryLiftFirst_planarNormalizedBlock_embedding_of_reference_agreement
    h₃ P hP hM root ht φ hφ
  let map (X : CylBlocks) : PlanarBlocks :=
    ⟨embed X, let ⟨I, read⟩ := (hEmbed X).2; expandedWindow_of_readout P root I read⟩
  have recover (X : AuxiliaryInterfaceHistory S) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
      (σ : Cube → Bool) (τ : SosFinitePlanarState φ.spin)
      (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
      (hs : {c | τ.val c ≠ φ.spin c} = {c | IsWCube W c ∧ σ c ≠ ρ c}) :
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin τ = σ :=
    auxiliaryLiftFirst_periodizeStage_eq_of_exact_support X h₃ P hP root ht hW σ hσ τ hs
  have onto : Function.Surjective map := by
    intro goal
    let H := goal.val.val
    obtain ⟨X, XT, XF, XI⟩ := auxiliaryLiftFirst_planarHistory_has_periodization_of_expanded
      h₃ P hP hM root ht H hφ goal.property
    have XW := auxiliaryLiftFirst_periodizedHistory_window_subset h₃ P hP hM root ht H hφ goal.property X XT XF XI
    obtain ⟨K, I, s, read⟩ := auxiliaryLiftFirst_planarHistory_expandedGraph_of_reference_agreement
      X h₃ P hP hM root ht XW φ hφ
    have eq : K = H := auxiliaryLiftFirst_planarHistory_eq_of_periodized_expanded P root ht K H
      (expandedWindow_of_readout P root I read) goal.property
      ((recover X XW _ _ (Or.inl rfl) s.1).trans XT)
      ((recover X XW _ _ (Or.inr (Or.inl rfl)) s.2.1).trans XF)
      ((recover X XW _ ⟨K.interface.val, K.interface_relative_finite⟩
        (Or.inr (Or.inr rfl)) s.2.2).trans XI)
    have Xconn : (overlapGraph (auxiliaryLiftFirstExpandedFootprint X)).Connected :=
      I.connected_iff.mp (eq.symm ▸ goal.val.property)
    let b : CylBlocks := ⟨⟨X, (auxiliaryLiftFirst_normalized_iff_expandedConnected X).mpr Xconn⟩, XW⟩
    have sb := (hEmbed b).1
    have bEq : (embed b).val = H :=
      auxiliaryLiftFirst_planarHistory_eq_of_periodized_expanded P root ht (embed b).val H
        (map b).property goal.property
        ((recover X XW _ _ (Or.inl rfl) sb.1).trans XT)
        ((recover X XW _ _ (Or.inr (Or.inl rfl)) sb.2.1).trans XF)
        ((recover X XW _ ⟨(embed b).val.interface.val, (embed b).val.interface_relative_finite⟩
          (Or.inr (Or.inr rfl)) sb.2.2).trans XI)
    exact ⟨b, Subtype.ext (Subtype.ext bEq)⟩
  have inj : Function.Injective map := fun _ _ h => embed.injective (congrArg Subtype.val h)
  exact ⟨Equiv.ofBijective map ⟨inj, onto⟩, hEmbed⟩

end
end TiltedIsing.Impl.RG
