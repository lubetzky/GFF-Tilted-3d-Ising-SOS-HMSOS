-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchExpanded
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarSlotCarrier
import TiltedIsing.Impl.Interface.InterfacePlanarSwapGraph
import TiltedIsing.Impl.Sos.PlanarHistoryUniqueness

/-! # The actual block equivalence across aligned planar continuations -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

private theorem planarSwap_eq_of_same_history {φ ψ : PlanarFootprintReference}
    {V W : Set OrientedReferenceFace}
    (vφ : V ⊆ orientedReferenceFaces φ.spin) (vψ : V ⊆ orientedReferenceFaces ψ.spin)
    (wφ : W ⊆ orientedReferenceFaces φ.spin) (wψ : W ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ V) (K : InterfacePlanarPatternHistory φ W)
    (same : H.val = K.val) :
    (interfacePlanarSwap_equiv φ ψ V vφ vψ H).val =
      (interfacePlanarSwap_equiv φ ψ W wφ wψ K).val := by
  obtain ⟨H, hV, hDV⟩ := H
  obtain ⟨K, hW, hDW⟩ := K
  change H = K at same
  subst K
  apply interfacePlanarHistory_eq_of_states
  · apply TiltedIsing.Impl.Sos.planarHistory_eq_of_states <;> rfl
  · rfl

variable (T : Finset (HexVertex × HexVertex))

private def planarBlockSwap (φ ψ : PlanarFootprintReference)
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (B : AuxiliaryLiftFirstPlanarWindowBlock φ T) :
    AuxiliaryLiftFirstPlanarWindowBlock ψ T :=
  (auxiliaryLiftFirst_planarWindowBlock_expansion_of_patch_agreement φ ψ T hφ hψ B agree).choose_spec.choose

private theorem planarBlockSwap_leftInverse (φ ψ : PlanarFootprintReference)
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    Function.LeftInverse
      (planarBlockSwap T ψ φ hψ hφ (fun c hc => (agree c hc).symm))
      (planarBlockSwap T φ ψ hφ hψ agree) := by
  intro B
  let P := orientedReferenceFaces φ.spin ∩ orientedReferenceFaces ψ.spin
  let Q := orientedReferenceFaces ψ.spin ∩ orientedReferenceFaces φ.spin
  let E := interfacePlanarSwap_equiv φ ψ P Set.inter_subset_left Set.inter_subset_right
  let F := interfacePlanarSwap_equiv ψ φ Q Set.inter_subset_left Set.inter_subset_right
  let read := auxiliaryLiftFirst_planarWindowBlock_expansion_of_patch_agreement φ ψ T hφ hψ B agree
  let B' := planarBlockSwap T φ ψ hφ hψ agree B
  let back := auxiliaryLiftFirst_planarWindowBlock_expansion_of_patch_agreement ψ φ T hψ hφ B'
    (fun c hc => (agree c hc).symm)
  let H := read.choose
  let K := back.choose
  have hB : H.val = B.val.val := read.choose_spec.choose_spec.1
  have hB' : B'.val.val = (E H).val := read.choose_spec.choose_spec.2.1
  have hK : K.val = B'.val.val := back.choose_spec.choose_spec.1
  have hback : back.choose_spec.choose.val.val = (F K).val := back.choose_spec.choose_spec.2.1
  have he : (F K).val = (E.symm (E H)).val :=
    planarSwap_eq_of_same_history Set.inter_subset_left Set.inter_subset_right
      Set.inter_subset_right Set.inter_subset_left K (E H) (hK.trans hB')
  apply Subtype.ext
  apply Subtype.ext
  exact hback.trans (he.trans ((congrArg Subtype.val (E.symm_apply_apply H)).trans hB))

private theorem planarSwap_retainedSlots {φ ψ : PlanarFootprintReference}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P) :
    let H' := (interfacePlanarSwap_equiv φ ψ P hφP hψP H).val
    ∃ e : AuxiliaryLiftFirstPlanarOwner H.val ≃ AuxiliaryLiftFirstPlanarOwner H',
      ∀ d j, auxiliaryLiftFirstPlanarRetainedSlot H' (e d) j =
        auxiliaryLiftFirstPlanarRetainedSlot H.val d j := by
  obtain ⟨H, hP, hD⟩ := H
  intro H'
  let E : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstPlanarOwner H' :=
    Equiv.sumCongr (H.lower.rebaseDefectEquiv ψ P hP hψP)
      (interfacePlanarSwap_verticalEquiv H P hP hψP hD)
  have dir (d : AuxiliaryLiftFirstPlanarOwner H) :
      auxiliaryLiftFirstPlanarOwnerDirection H' (E d) =
        auxiliaryLiftFirstPlanarOwnerDirection H d := by
    rcases d with (a | a) | a <;> rfl
  have faces (d : AuxiliaryLiftFirstPlanarOwner H) :
      auxiliaryLiftFirstPlanarRetainedOwnerFaces H' (E d) =
        auxiliaryLiftFirstPlanarRetainedOwnerFaces H d := by
    cases d with
    | inl d =>
      have h := H.lower.rebase_coverFaces ψ P hP hψP d
      cases d <;> exact h
    | inr d => exact interfacePlanarSwap_verticalEquiv_footprint H P hP hψP hD d
  exact ⟨E, fun d j => by unfold auxiliaryLiftFirstPlanarRetainedSlot; rw [faces, dir]⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On an aligned common planar tile window the actual block types
-- correspond bijectively, retaining exact tiles, excess and stage traces.
theorem auxiliaryLiftFirst_planarWindowBlock_equiv_of_patch_agreement
    (φ ψ : PlanarFootprintReference)
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    ∃ e : AuxiliaryLiftFirstPlanarWindowBlock φ T ≃ AuxiliaryLiftFirstPlanarWindowBlock ψ T,
      ∀ B, (e B).val.val.excess = B.val.val.excess ∧
        auxiliaryLiftFirstPlanarBlockFootprint ψ T (e B) = auxiliaryLiftFirstPlanarBlockFootprint φ T B ∧
        (∀ c, MeetsW (triangleSupport T : Set HexVertex) c →
          (e B).val.val.lower.intermediate.val c = B.val.val.lower.intermediate.val c ∧
          (e B).val.val.lower.finalState.val c = B.val.val.lower.finalState.val c ∧
          (e B).val.val.interface.val c = B.val.val.interface.val c) ∧
        ∃ E : AuxiliaryLiftFirstPlanarOwner B.val.val ≃ AuxiliaryLiftFirstPlanarOwner (e B).val.val,
          ∀ d j, auxiliaryLiftFirstPlanarRetainedSlot (e B).val.val (E d) j =
            auxiliaryLiftFirstPlanarRetainedSlot B.val.val d j := by
  let e : AuxiliaryLiftFirstPlanarWindowBlock φ T ≃ AuxiliaryLiftFirstPlanarWindowBlock ψ T :=
    { toFun := planarBlockSwap T φ ψ hφ hψ agree
      invFun := planarBlockSwap T ψ φ hψ hφ (fun c hc => (agree c hc).symm)
      left_inv := planarBlockSwap_leftInverse T φ ψ hφ hψ agree
      right_inv := planarBlockSwap_leftInverse T ψ φ hψ hφ (fun c hc => (agree c hc).symm) }
  refine ⟨e, fun B => ?_⟩
  let H := auxiliaryLiftFirst_planarWindowBlock_expansion_of_patch_agreement φ ψ T hφ hψ B agree
  have h := H.choose_spec.choose_spec
  refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  have owners := planarSwap_retainedSlots _ Set.inter_subset_left Set.inter_subset_right H.choose
  rw [h.1, ← h.2.1] at owners
  exact owners

end
end TiltedIsing.Impl.RG
