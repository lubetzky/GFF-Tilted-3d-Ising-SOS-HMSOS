-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarEnergy
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReferenceMarks
import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive

/-! # Actual planar block and label weights on a common continuation -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §3.3.8 [`sec:interface-perturbed-absolute-history`], and Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- The embedded normalized blocks on one proper planar continuation keep
-- their expanded geometry and their physical excess. On that continuation,
-- all subset interaction weights and individual reference incidences agree.
theorem auxiliaryLiftFirst_planarNormalizedBlock_weights_of_reference_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c →
      φ.spin c = auxiliaryReference (interfaceMatchingSectorOf n a b hn M) c) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let W := P.liftComponent root
    let height := matchingHeight S.planeMatching root.val.1
    let Blocks := {X : AuxiliaryLiftFirstNormalizedBlock S // auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}
    let castBlocks : AuxiliaryLiftFirstNormalizedBlock S ≃ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s) :=
      Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply S).symm)
    let f := Function.Embedding.subtype (fun X : AuxiliaryLiftFirstNormalizedBlock S =>
      auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport) |>.trans castBlocks.toEmbedding
    AuxiliarySectorVerticalActive S →
    ∃ e : Blocks ↪ AuxiliaryLiftFirstPlanarNormalizedBlock φ,
      (∀ X : Blocks, ((e X).val.excess : ℝ) = X.val.val.history.excess ∧
        AuxiliaryLiftFirstPlanarHistorySupport X.val.val W (e X).val ∧
        ∃ I : auxiliaryLiftFirstPlanarExpandedGraph (e X).val ≃g overlapGraph
            (auxiliaryLiftFirstExpandedFootprint X.val.val),
          ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W
            (auxiliaryLiftFirstPlanarExpandedComponent (e X).val C)
            (cylLiftFirstInterfaceExpandedFootprint X.val.val.history (I C))) ∧
      ∀ x : InterfaceLabelsOverPattern U.family s (U.projectedCarrier (some s)) P root,
        let y := U.planarLabelLift n a b hn M P hP hM root height ht x
        let A := auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin y.val
        let D := auxiliaryReferenceMarkSites U s x.val
        (∀ (J : Finset Blocks) (t : ℝ),
          auxiliaryLiftFirstNormalizedInteractionWeight U s t (J.map f) x.val =
            contactActivity U.family t none y.val *
              (interfacePerturbedMobiusCoefficient
                (auxiliaryLiftFirstPlanarNormalizedContact U y.val φ.spin (fun X => (e X).val.interface.val)) J : ℝ)) ∧
        ∃ k : ↥A ≃ ↥D,
          (∀ p : ↥A, (k p).val = (U.auxiliaryPlaquetteEquiv s).symm
            (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (U.family.planarPlaquetteEquiv p.val))) ∧
          ∀ (p : ↥A) (t : ℝ),
            auxiliaryReferenceMarkWeight U s t ⟨x.val, k p⟩ =
              contactActivity U.family t none y.val / (A.card : ℝ) := by
  intro S s W height Blocks castBlocks f h₃
  have hS : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  have lift := auxiliaryLiftFirst_planarNormalizedBlock_embedding_with_excess_of_reference_agreement U s
  rw [hS] at lift
  obtain ⟨e, he⟩ := lift h₃ P hP hM root ht φ hφ
  refine ⟨e, fun X => (he X).2, ?_⟩
  intro x y A D
  have cast_interface (Q Q' : InterfaceMatchingSector) (h : Q = Q') (Z : AuxiliaryLiftFirstNormalizedBlock Q) :
      (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) Z).val.history.interface =
        Z.val.history.interface := by
    subst Q'
    rfl
  have hs : AuxiliarySectorVerticalActive (U.sectorEquiv s) := hS.symm ▸ h₃
  have hfinite (X : Blocks) := auxiliaryHistory_plaquettes_finite U s (f X).val hs
  have href (c : Cube) (hc : MeetsW W c) :
      φ.spin c = auxiliaryReference (U.sectorEquiv s) c := by rw [hS]; exact hφ c hc
  have hSpin (X : Blocks) (c : Cube) (hc : MeetsW W c) :
      (e X).val.interface.val c = (f X).val.history.interface c :=
    ((he X).1 c hc).trans (congrFun (cast_interface _ _ hS.symm X.val) c).symm
  exact ⟨fun J t => auxiliaryLiftFirstNormalizedInteractionWeight_eq_planar_of_agreement
      U hn M P hP hM root ht t x f φ.spin (fun X => (e X).val.interface.val) hfinite href hSpin J,
    auxiliaryLiftFirst_planarReferenceMarks_of_reference_agreement U hn M P hP hM root ht φ hφ x⟩

end
end TiltedIsing.Impl.RG
