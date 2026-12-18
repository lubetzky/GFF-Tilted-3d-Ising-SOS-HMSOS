-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarClosure
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedGraph
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback

/-! # Normalized planar blocks for the lift-first gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical

/-- The planar expanded overlap graph uses the actual expanded base masks. -/
def auxiliaryLiftFirstPlanarExpandedGraph {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ) :
    SimpleGraph H.overlapGraph.ConnectedComponent where
  Adj a b := a ≠ b ∧
    (auxiliaryLiftFirstPlanarExpandedComponent H a ∩ auxiliaryLiftFirstPlanarExpandedComponent H b).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A normalized planar block is one connected group after expansion. -/
abbrev AuxiliaryLiftFirstPlanarNormalizedBlock (φ : PlanarFootprintReference) :=
  {H : InterfaceFinitePlanarHistory φ // (auxiliaryLiftFirstPlanarExpandedGraph H).Connected}

-- Statement (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The whole expanded
-- overlap graph of an actual cylindrical block is the overlap graph of the
-- finite planar history. Each vertex keeps its exact expanded pattern.
theorem auxiliaryLiftFirst_planarHistory_expandedGraph_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    let W := P.liftComponent root
    ∃ (H : InterfaceFinitePlanarHistory φ)
      (e : auxiliaryLiftFirstPlanarExpandedGraph H ≃g overlapGraph (auxiliaryLiftFirstExpandedFootprint X)),
      AuxiliaryLiftFirstPlanarHistorySupport X W H ∧
      ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W
        (auxiliaryLiftFirstPlanarExpandedComponent H C)
        (cylLiftFirstInterfaceExpandedFootprint X.history (e C)) := by
  intro W
  obtain ⟨H, base, support, read⟩ :=
    auxiliaryLiftFirst_planarHistory_expandedComponents_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  let e := base.connectedComponentEquiv
  let G := auxiliaryPeriodMap S
  let A := auxiliaryLiftFirstPlanarExpandedComponent H
  let B := auxiliaryLiftFirstExpandedFootprint X
  have code (C : H.overlapGraph.ConnectedComponent) :
      cylOrientedFace G '' A C = (B (e C) : Set (CylOrientedFace G)) := by
    rw [(read C).1]
    exact (Set.Finite.coe_toFinset _).symm
  let E : auxiliaryLiftFirstPlanarExpandedGraph H ≃g overlapGraph B :=
    { toEquiv := e
      map_rel_iff' := by
        intro C D
        change (e C ≠ e D ∧ ¬ Disjoint (B (e C)) (B (e D))) ↔
          (C ≠ D ∧ (A C ∩ A D).Nonempty)
        refine and_congr (not_congr e.injective.eq_iff) ?_
        rw [Finset.not_disjoint_iff]
        constructor
        · rintro ⟨q, hqC, hqD⟩
          obtain ⟨f, hf, he⟩ := (code C).symm ▸ (show q ∈ (B (e C) : Set _) from hqC)
          obtain ⟨g, hg, hgq⟩ := (code D).symm ▸ (show q ∈ (B (e D) : Set _) from hqD)
          have hfg := auxiliaryLiftFirst_planarFaceProjection_injOn P root ht
            ((read C).2 f hf) ((read D).2 g hg) (he.trans hgq.symm)
          exact ⟨f, hf, hfg.symm ▸ hg⟩
        · rintro ⟨f, hfC, hfD⟩
          have hc : cylOrientedFace G f ∈ (B (e C) : Set (CylOrientedFace G)) := by
            rw [← code C]
            exact Set.mem_image_of_mem _ hfC
          have hd : cylOrientedFace G f ∈ (B (e D) : Set (CylOrientedFace G)) := by
            rw [← code D]
            exact Set.mem_image_of_mem _ hfD
          exact ⟨_, hc, hd⟩ }
  exact ⟨H, E, support, read⟩

-- Statement (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- A single normalized cylindrical block lifts to a finite normalized
-- planar block using its actual expanded graph.
theorem auxiliaryLiftFirst_normalizedBlock_has_planarLift_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryLiftFirstNormalizedBlock S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    ∃ H : AuxiliaryLiftFirstPlanarNormalizedBlock φ,
      AuxiliaryLiftFirstPlanarHistorySupport X.val (P.liftComponent root) H.val ∧
      ∃ e : auxiliaryLiftFirstPlanarExpandedGraph H.val ≃g overlapGraph (auxiliaryLiftFirstExpandedFootprint X.val),
        ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) (P.liftComponent root)
          (auxiliaryLiftFirstPlanarExpandedComponent H.val C)
          (cylLiftFirstInterfaceExpandedFootprint X.val.history (e C)) := by
  obtain ⟨H, e, support, read⟩ :=
    auxiliaryLiftFirst_planarHistory_expandedGraph_of_reference_agreement X.val h₃ P hP hM root ht hW φ hφ
  have hconn := (auxiliaryLiftFirst_normalized_iff_expandedConnected X.val).mp X.property
  exact ⟨⟨H, e.connected_iff.mpr hconn⟩, support, e, read⟩

/-- A proper planar continuation exists for every embedded normalized block. -/
theorem auxiliaryLiftFirst_normalizedBlock_has_planarLift {S : InterfaceMatchingSector}
    (X : AuxiliaryLiftFirstNormalizedBlock S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport) :
    ∃ (φ : PlanarFootprintReference) (H : AuxiliaryLiftFirstPlanarNormalizedBlock φ),
      AuxiliaryLiftFirstPlanarHistorySupport X.val (P.liftComponent root) H.val ∧
      ∃ e : auxiliaryLiftFirstPlanarExpandedGraph H.val ≃g overlapGraph (auxiliaryLiftFirstExpandedFootprint X.val),
        ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) (P.liftComponent root)
          (auxiliaryLiftFirstPlanarExpandedComponent H.val C)
          (cylLiftFirstInterfaceExpandedFootprint X.val.history (e C)) := by
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S P root ht
  obtain ⟨H, read⟩ := auxiliaryLiftFirst_normalizedBlock_has_planarLift_of_reference_agreement
    X h₃ P hP hM root ht hW φ hφ
  exact ⟨φ, H, read⟩

-- Statement (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- All normalized cylindrical blocks inside the embedded pattern embed
-- into normalized planar histories on the same proper continuation.
-- Every copied block retains the exact expanded footprint of each of
-- its base components, using the graph isomorphism for that block.
theorem auxiliaryLiftFirst_planarNormalizedBlock_embedding_of_reference_agreement {S : InterfaceMatchingSector}
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    let W := P.liftComponent root
    let Blocks := {X : AuxiliaryLiftFirstNormalizedBlock S // auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}
    ∃ e : Blocks ↪ AuxiliaryLiftFirstPlanarNormalizedBlock φ,
      ∀ X : Blocks, AuxiliaryLiftFirstPlanarHistorySupport X.val.val W (e X).val ∧
        ∃ I : auxiliaryLiftFirstPlanarExpandedGraph (e X).val ≃g overlapGraph
            (auxiliaryLiftFirstExpandedFootprint X.val.val),
          ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W
            (auxiliaryLiftFirstPlanarExpandedComponent (e X).val C)
            (cylLiftFirstInterfaceExpandedFootprint X.val.val.history (I C)) := by
  intro W Blocks
  let G := auxiliaryPeriodMap S
  have lift (X : Blocks) :=
    auxiliaryLiftFirst_normalizedBlock_has_planarLift_of_reference_agreement
      X.val h₃ P hP hM root ht X.property φ hφ
  let H (X : Blocks) : AuxiliaryLiftFirstPlanarNormalizedBlock φ := (lift X).choose
  have recover (X : Blocks) :
      auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin
        ⟨(H X).val.interface.val, (H X).val.interface_relative_finite⟩ = X.val.val.history.interface :=
    auxiliaryLiftFirst_periodizeStage_eq_of_exact_support X.val.val h₃ P hP root ht X.property
      _ (Or.inr (Or.inr rfl)) _ (lift X).choose_spec.1.2.2
  have inj : Function.Injective H := by
    intro X Y he
    apply Subtype.ext
    apply Subtype.ext
    apply auxiliaryHistory_interface_injective S
    exact (recover X).symm.trans (he ▸ recover Y)
  exact ⟨⟨H, inj⟩, fun X => (lift X).choose_spec⟩

end TiltedIsing.Impl.RG
