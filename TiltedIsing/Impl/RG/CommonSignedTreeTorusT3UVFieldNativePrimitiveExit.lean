-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeWindow

/-! # The native complement of the matched primitive mask -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

private theorem uvField_masks_sub_eq_missingOwner {H : Type*} [Fintype H]
    {k : ℕ} {A : Type*} (owner : H → Fin k → A)
    (U V : Finset A) (hVU : V ⊆ U) (f : H → ℂ) :
    (∑ h ∈ Finset.univ.filter (fun h => ∀ v, owner h v ∈ U), f h) -
      (∑ h ∈ Finset.univ.filter (fun h => ∀ v, owner h v ∈ V), f h) =
      ∑ h ∈ Finset.univ.filter (fun h =>
        (∀ v, owner h v ∈ U) ∧ ∃ v, owner h v ∉ V), f h := by
  let mask := Finset.univ.filter (fun h => ∀ v, owner h v ∈ U)
  let keep := fun h => ∀ v, owner h v ∈ V
  have hV : mask.filter keep = Finset.univ.filter keep := by
    ext h
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, keep]
    exact ⟨fun h => h.2, fun h => ⟨fun j => hVU (h j), h⟩⟩
  have hExit : mask.filter (fun h => ¬ keep h) =
      Finset.univ.filter (fun h => (∀ v, owner h v ∈ U) ∧ ∃ v, owner h v ∉ V) := by
    ext h
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, keep, not_forall]
  change (∑ h ∈ mask, f h) - (∑ h ∈ Finset.univ.filter keep, f h) = _
  rw [← hV, ← hExit, ← Finset.sum_filter_add_sum_filter_not (p := keep) (s := mask) f,
    add_sub_cancel_left]

/-- The change from the original native endpoint window to its matched
part is the signed sum of exactly the histories with a missing owner.
The signed BBF factor and its receiving variables stay on the same
history. In particular, a history with several missing owners is
counted once. This is the native exit to add to the matched same-tree
difference and the independent planar exit. -/
theorem physicalT3_uvNativeJetHistoryWindow_sub_matchedMask_eq_exit
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k d : ℕ) (U V : Finset (UVNativeFieldEndpoint T)) (hVU : V ⊆ U)
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U α x -
        physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d V α x =
      ∑ h ∈ Finset.univ.filter (fun h : H =>
        (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V),
        uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  let f := fun h : H => uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x
  have hAll := physicalT3_uvNativeJetHistoryVertexWindow_eq_sum_mask
    F β ξ hT G frame O ix cut r k d U α x
  have hMatched := physicalT3_uvNativeJetHistoryVertexWindow_eq_sum_mask
    F β ξ hT G frame O ix cut r k d V α x
  refine (congrArg₂ (fun a b : ℂ => a - b) hAll hMatched).trans ?_
  simpa only [f] using uvField_masks_sub_eq_missingOwner (fun h : H => h.val.1) U V hVU f

end TiltedIsing.Impl.RG.Packet3
