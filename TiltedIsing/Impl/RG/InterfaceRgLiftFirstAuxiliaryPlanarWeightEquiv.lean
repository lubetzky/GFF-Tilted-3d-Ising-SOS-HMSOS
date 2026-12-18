-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarBlockEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarWeights
import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness

/-! # Weighted equivalence of the two block carriers -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem planarStates_eq_of_support {φ : PlanarFootprintReference}
    {H K : InterfaceFinitePlanarHistory φ}
    (hT : {c | H.lower.intermediate.val c ≠ φ.spin c} = {c | K.lower.intermediate.val c ≠ φ.spin c})
    (hF : {c | H.lower.finalState.val c ≠ φ.spin c} = {c | K.lower.finalState.val c ≠ φ.spin c})
    (hI : {c | H.interface.val c ≠ φ.spin c} = {c | K.interface.val c ≠ φ.spin c}) : H = K := by
  have eq {σ τ : Cube → Bool} (h : {c | σ c ≠ φ.spin c} = {c | τ c ≠ φ.spin c}) : σ = τ := by
    funext c
    have h' : σ c ≠ φ.spin c ↔ τ c ≠ φ.spin c := Set.ext_iff.mp h c
    cases hs : σ c <;> cases ht : τ c <;> cases hφ : φ.spin c <;> simp_all
  exact interfacePlanarHistory_eq_of_states H K
    (planarHistory_eq_of_states H.lower K.lower (eq hT) (eq hF)) (eq hI)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §3.3.8 [`sec:interface-perturbed-absolute-history`], and Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- The bijection on embedded normalized blocks preserves the excess,
-- the exact expanded masks, all subset interaction terms, and the
-- individual reference mark weights on the same proper continuation.
theorem auxiliaryLiftFirst_planarNormalizedBlock_weightEquiv_of_reference_agreement {C₀ : ℕ}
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
    let PlanarBlocks := {H : AuxiliaryLiftFirstPlanarNormalizedBlock φ //
      ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H.val C) ⊆ W}
    AuxiliarySectorVerticalActive S →
    ∃ e : Blocks ≃ PlanarBlocks,
      (∀ X : Blocks, ((e X).val.val.excess : ℝ) = X.val.val.history.excess ∧
        AuxiliaryLiftFirstPlanarHistorySupport X.val.val W (e X).val.val ∧
        ∃ I : auxiliaryLiftFirstPlanarExpandedGraph (e X).val.val ≃g overlapGraph
            (auxiliaryLiftFirstExpandedFootprint X.val.val),
          ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W
            (auxiliaryLiftFirstPlanarExpandedComponent (e X).val.val C)
            (cylLiftFirstInterfaceExpandedFootprint X.val.val.history (I C))) ∧
      ∀ x : InterfaceLabelsOverPattern U.family s (U.projectedCarrier (some s)) P root,
        let y := U.planarLabelLift n a b hn M P hP hM root height ht x
        let A := auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin y.val
        let D := auxiliaryReferenceMarkSites U s x.val
        (∀ (J : Finset Blocks) (t : ℝ),
          auxiliaryLiftFirstNormalizedInteractionWeight U s t (J.map f) x.val =
            contactActivity U.family t none y.val *
              (interfacePerturbedMobiusCoefficient
                (auxiliaryLiftFirstPlanarNormalizedContact U y.val φ.spin (fun X => (e X).val.val.interface.val)) J : ℝ)) ∧
        ∃ k : ↥A ≃ ↥D,
          (∀ p : ↥A, (k p).val = (U.auxiliaryPlaquetteEquiv s).symm
            (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (U.family.planarPlaquetteEquiv p.val))) ∧
          ∀ (p : ↥A) (t : ℝ),
            auxiliaryReferenceMarkWeight U s t ⟨x.val, k p⟩ =
              contactActivity U.family t none y.val / (A.card : ℝ) := by
  intro S s W height Blocks castBlocks f PlanarBlocks h₃
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarNormalizedBlock_equiv_of_reference_agreement
    h₃ P hP hM root ht φ hφ
  obtain ⟨w, hw, marks⟩ := auxiliaryLiftFirst_planarNormalizedBlock_weights_of_reference_agreement
    U hn M P hP hM root ht φ hφ h₃
  have same (X : Blocks) : (w X).val = (e X).val.val := by
    have s₁ := (hw X).2.1
    have s₂ := (he X).1
    exact planarStates_eq_of_support (s₁.1.trans s₂.1.symm) (s₁.2.1.trans s₂.2.1.symm)
      (s₁.2.2.trans s₂.2.2.symm)
  have stages : (fun X : Blocks => (w X).val.interface.val) =
      fun X : Blocks => (e X).val.val.interface.val := by
    funext X
    rw [same X]
  refine ⟨e, fun X => ⟨?_, (he X).1, (he X).2⟩, ?_⟩
  · calc
      _ = ((w X).val.excess : ℝ) :=
        congrArg (fun H : InterfaceFinitePlanarHistory φ => (H.excess : ℝ)) (same X).symm
      _ = _ := (hw X).1
  · intro x
    have hm := marks x
    rw [stages] at hm
    exact hm

end
end TiltedIsing.Impl.RG
