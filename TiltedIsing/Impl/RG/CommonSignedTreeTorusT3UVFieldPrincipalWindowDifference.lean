-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalHistoryTelescope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativePrimitiveExit

/-! # The same-tree comparison with both primitive-window complements -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- Centering by the actual empty planar row gives an exact zero at order
zero, even before taking a limit or applying the exterior projection. -/
theorem physicalT3_uvDerivativeWindow_zero_of_emptyPlanarRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (U : Finset (UVNativeFieldEndpoint T))
    (p : Finset HexVertex → FiniteVolumeJetIndex Γ[T] → ℂ)
    (patch : Finset HexVertex) (j : FiniteVolumeJetIndex Γ[T])
    (hEmpty : p patch j = p ∅ j) :
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U 0 j -
      (p patch j - p ∅ j) = 0 := by
  simp only [physicalT3UVPinnedNativeJetVertexWindow, hEmpty, sub_self, Pi.zero_apply]

/-- The entire signed missing-owner sum receives the same pin,
permutation and phase as the matched native rows. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_sub_matchedMask_eq_exit
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (U V : Finset (UVNativeFieldEndpoint T)) (hVU : V ⊆ U)
    (j : FiniteVolumeJetIndex Γ[T]) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let D := physicalNativeShellChart (movingNativeChart O)
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k+1) j -
      physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r V (k+1) j =
      uvFieldPinAlternating G D (fun d α x =>
        ∑ h ∈ Finset.univ.filter (fun h : H =>
          (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V),
          uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x) j := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  intro D
  let native (S : Finset (UVNativeFieldEndpoint T)) d α x :=
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d S α x
  have hPin (S : Finset (UVNativeFieldEndpoint T)) :
      physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r S (k+1) j =
        uvFieldPinAlternating G D (native S) j := by
    simp only [physicalT3UVPinnedNativeJetVertexWindow, uvFieldPinAlternating, native, D]
  let exit (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ :=
    ∑ h ∈ Finset.univ.filter (fun h : H =>
      (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V),
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x
  have hRaw (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
      native U d α x - native V d α x = exit d α x := by
    simpa only [native, exit] using physicalT3_uvNativeJetHistoryWindow_sub_matchedMask_eq_exit
      F β ξ hT G frame O ix cut r k d U V hVU α x
  have hRawFun : (fun d α x => native U d α x - native V d α x) = exit :=
    funext fun d => funext fun α => funext fun x => hRaw d α x
  have hAlt :=
    congrArg (fun c => uvFieldPinAlternating G D c j) hRawFun
  calc
    _ = uvFieldPinAlternating G D (native U) j - uvFieldPinAlternating G D (native V) j :=
      congrArg₂ (fun a b : ℂ => a - b) (hPin U) (hPin V)
    _ = uvFieldPinAlternating G D (fun d α x => native U d α x - native V d α x) j :=
      uvFieldPinAlternating_sub G D (native U) (native V) j
    _ = _ := hAlt

/-- Compare the original native window and the independent planar row.
The planar section readback is needed only after the signed receiving
test, where the finite-section Gaussian identity gives it. The same
native length cuts both long rows. The native owner exit and the signed
planar exit enter exactly once. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_sub_plane_eq_cut_of_signedReadback
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (U V : Finset (UVNativeFieldEndpoint T)) (hVU : V ⊆ U)
    (Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × Q[T] → ℂ)
    (length : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) →
      UVNativeFieldHistory T k → Option ℝ)
    (plane planeExit : FiniteVolumeJetIndex Γ[T] → ℂ)
    (j : FiniteVolumeJetIndex Γ[T]) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ V)
    let R := vacuumTreeSystole T / 4
    let D := physicalNativeShellChart (movingNativeChart O)
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let receive := uvNativeFieldHistoryReceiving G frame O ix cut r
    let principal (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) (h : H) :=
      uvFieldPrincipalHistoryRow F β ξ hT cut G.twist Cₚ receiveₚ h (fun i => (α i, x i))
    let short (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) (h : H) :=
      uvFieldPrincipalHistoryFirstChanges F β ξ hT cut G.twist C Cₚ receive receiveₚ h
        (fun i => (α i, x i))
    let native (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) (h : H) :=
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x
    let difference d α x h := native d α x h - principal d α x h
    uvFieldPinAlternating G D (fun d α x => ∑ h ∈ mask, principal d α x h) j =
      plane j + planeExit j →
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k+1) j - plane j =
      uvFieldPinAlternating G D (fun d α x =>
        (∑ h ∈ mask, if (length d α x h).any (fun L => decide (L < R))
          then short d α x h else 0) +
        (∑ h ∈ mask, if (length d α x h).any (fun L => decide (R ≤ L))
          then difference d α x h else 0) +
        (∑ h ∈ mask, if (length d α x h).isNone then difference d α x h else 0)) j +
      uvFieldPinAlternating G D (fun d α x =>
        ∑ h ∈ Finset.univ.filter (fun h : H =>
          (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V), native d α x h) j + planeExit j := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  intro mask R D C receive principal short native difference hPlane
  let planar d α x := ∑ h ∈ mask, principal d α x h
  have hCut := physicalT3_uvPinnedNativeJetVertexWindow_sub_eq_markedCut_of_principalReadback
    F β ξ hT G frame O ix cut r k V Cₚ receiveₚ length planar (fun _ _ _ => 0) j
    (fun d α x => (sub_zero (planar d α x)).symm)
  have hExit := physicalT3_uvPinnedNativeJetVertexWindow_sub_matchedMask_eq_exit
    F β ξ hT G frame O ix cut r k U V hVU j
  let N (S : Finset (UVNativeFieldEndpoint T)) :=
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r S (k+1) j
  calc
    N U - plane j =
        (N V - uvFieldPinAlternating G D planar j) + (N U - N V) + planeExit j := by
      rw [show uvFieldPinAlternating G D planar j = plane j + planeExit j from hPlane]
      abel
    _ = _ := by
      simpa only [add_zero] using congrArg₂ (fun a b : ℂ => a + b + planeExit j) hCut hExit

end TiltedIsing.Impl.RG.Packet3
