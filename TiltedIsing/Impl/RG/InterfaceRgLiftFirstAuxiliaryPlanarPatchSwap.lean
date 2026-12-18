-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGas
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapEquiv
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer
import TiltedIsing.Impl.Interface.InterfacePlanarSwapChanges

/-! # The planar three-stage swap on the actual expanded window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

private theorem assignedFace_in_expanded {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (d : H.BaseObject) {q : OrientedReferenceFace}
    (hq : q ∈ H.assignedFootprint d) :
    q ∈ auxiliaryLiftFirstPlanarExpandedComponent H (H.overlapGraph.connectedComponentMk d) := by
  have href : q ∈ orientedReferenceFaces φ.spin := by
    cases d with
    | inl D =>
      obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hq
      exact H.lower.assignedFootprint_subset a ha
    | inr a => exact hq.1
  have hc : q ∈ H.componentFootprint (H.overlapGraph.connectedComponentMk d) :=
    Set.mem_iUnion₂.mpr ⟨d, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hq⟩
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty q.1
  exact ⟨href, v, hv, Or.inl ⟨q, hc, (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩⟩

private theorem expandedFace_in_window {φ : PlanarFootprintReference}
    (T : Finset (HexVertex × HexVertex)) (B : AuxiliaryLiftFirstPlanarWindowBlock φ T)
    (q : OrientedReferenceFace) (C : B.val.val.overlapGraph.ConnectedComponent)
    (hq : q ∈ auxiliaryLiftFirstPlanarExpandedComponent B.val.val C) :
    IsWBond (triangleSupport T : Set HexVertex) q.1 :=
  fun v hv => B.property C ⟨q, hq, (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩

private theorem bool_eq_of_agreement_on_change (a b σ : Bool)
    (h : (a ≠ σ) ↔ (b ≠ σ)) : a = b := by
  cases a <;> cases b <;> cases σ <;> simp_all

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The actual expanded support implies the common physical footprint
-- hypotheses of the planar swap. The rebased three-stage history
-- preserves the energy and all three spin traces over the window.
theorem auxiliaryLiftFirst_planarWindowBlock_swap_of_patch_agreement
    (φ ψ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (B : AuxiliaryLiftFirstPlanarWindowBlock φ T)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    let P := orientedReferenceFaces φ.spin ∩ orientedReferenceFaces ψ.spin
    ∃ H : InterfacePlanarPatternHistory φ P,
      H.val = B.val.val ∧
      let H' := (interfacePlanarSwap_equiv φ ψ P Set.inter_subset_left Set.inter_subset_right H).val
      H'.excess = B.val.val.excess ∧
      ∀ c, MeetsW (triangleSupport T : Set HexVertex) c →
        H'.lower.intermediate.val c = B.val.val.lower.intermediate.val c ∧
        H'.lower.finalState.val c = B.val.val.lower.finalState.val c ∧
        H'.interface.val c = B.val.val.interface.val c := by
  intro P
  let H := B.val.val
  have common (d : H.BaseObject) {q : OrientedReferenceFace} (hq : q ∈ H.assignedFootprint d) :
      q ∈ P := by
    have he := assignedFace_in_expanded H d hq
    obtain ⟨hl, hr⟩ := meetsW_of_face
      (expandedFace_in_window T B q (H.overlapGraph.connectedComponentMk d) he)
    exact ⟨he.1, (orientedReferenceFaces_mem_congr _ _ _ (agree _ hl) (agree _ hr)).mp he.1⟩
  have hLower (d : H.lower.Defect) : H.lower.assignedFootprint d ⊆ P :=
    fun _ hq => common (.inl (H.lower.overlapGraph.connectedComponentMk d))
      (Set.mem_iUnion₂.mpr ⟨d, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hq⟩)
  have hVertical (d : ↥H.vertical) : H.assignedFootprint (.inr d) ⊆ P :=
    fun _ hq => common (.inr d) hq
  let A : InterfacePlanarPatternHistory φ P := ⟨H, hLower, hVertical⟩
  let H' := (interfacePlanarSwap_equiv φ ψ P Set.inter_subset_left Set.inter_subset_right A).val
  refine ⟨A, rfl, interfacePlanarSwap_equiv_excess φ ψ P _ _ A, ?_⟩
  intro c hc
  have spin := agree c hc
  have outer := Set.ext_iff.mp (H.lower.rebase_intermediate_changes ψ P hLower Set.inter_subset_right) c
  have lower := Set.ext_iff.mp (H.lower.rebase_final_changes ψ P hLower Set.inter_subset_right) c
  have final := Set.ext_iff.mp
    (interfacePlanarSwap_complete_changes H P hLower Set.inter_subset_right hVertical) c
  change (H'.lower.intermediate.val c ≠ ψ.spin c) ↔ (H.lower.intermediate.val c ≠ φ.spin c) at outer
  change (H'.lower.finalState.val c ≠ ψ.spin c) ↔ (H.lower.finalState.val c ≠ φ.spin c) at lower
  change (H'.interface.val c ≠ ψ.spin c) ↔ (H.interface.val c ≠ φ.spin c) at final
  rw [← spin] at outer lower final
  exact ⟨bool_eq_of_agreement_on_change _ _ _ outer,
    bool_eq_of_agreement_on_change _ _ _ lower, bool_eq_of_agreement_on_change _ _ _ final⟩

end
end TiltedIsing.Impl.RG
