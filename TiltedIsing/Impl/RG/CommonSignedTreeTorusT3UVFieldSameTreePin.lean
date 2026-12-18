-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeWindow

/-! # The same-tree difference at a first-leg-pinned receiving coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Alternate the ordered receiving word with its first site fixed
at zero, then put the signed coefficient in the native chart gauge. -/
@[expose] noncomputable def uvFieldPinAlternating
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (c : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ) :
    FiniteVolumeJetIndex Γ[T] → ℂ :=
  physicalT3UVPinSiteCoefficient G D fun j =>
    let x : Fin (j.1+2) → Q[T] := Fin.cons 0 j.2.2
    physicalT3UVFieldAlternatingImageFibre
      (fun z => c (j.1+2) (fun i => (z i).1) (fun i => (z i).2))
      (fun i => (j.2.1 i, x i))

/-- Subtraction of the ordered words commutes with the exact signed
permutation average and first-leg gauge. -/
theorem uvFieldPinAlternating_sub
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (A B : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ) (j : FiniteVolumeJetIndex Γ[T]) :
    uvFieldPinAlternating G D A j - uvFieldPinAlternating G D B j =
      uvFieldPinAlternating G D (fun d α x => A d α x - B d α x) j := by
  simp only [uvFieldPinAlternating, physicalT3UVPinSiteCoefficient,
    physicalT3UVFieldAlternatingImageFibre, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Read the signed same-tree decomposition at the original
derivative-labelled receiving coordinate. Any planar readback here is
on absolute ordered words first, so its exits receive the same exterior
signs and gauge as the native words. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_sub_eq_sameTree_cut_of_wordReadbacks
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (U : Finset (UVNativeFieldEndpoint T))
    (principal shortChange : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) →
      UVNativeFieldHistory T k → ℂ)
    (length : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) →
      UVNativeFieldHistory T k → Option ℝ)
    (planar exit : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ)
    (j : FiniteVolumeJetIndex Γ[T]) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U)
    let R := vacuumTreeSystole T / 4
    let D := physicalNativeShellChart (movingNativeChart O)
    let difference d α x h :=
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x - principal d α x h
    (∀ d α x h, h ∈ mask → ∀ L, length d α x h = some L → L < R →
      difference d α x h = shortChange d α x h) →
    (∀ d α x, planar d α x = (∑ h ∈ mask, principal d α x h) - exit d α x) →
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k+1) j -
      uvFieldPinAlternating G D planar j =
      uvFieldPinAlternating G D (fun d α x =>
        (∑ h ∈ mask, if (length d α x h).any (fun L => decide (L < R))
          then shortChange d α x h else 0) +
        (∑ h ∈ mask, if (length d α x h).any (fun L => decide (R ≤ L))
          then difference d α x h else 0) +
        (∑ h ∈ mask, if (length d α x h).isNone then difference d α x h else 0) + exit d α x) j := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  intro mask R D difference hShort hPlane
  let native d α x :=
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U α x
  have hNative :
      physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k+1) j =
        uvFieldPinAlternating G D native j := by
    simp only [physicalT3UVPinnedNativeJetVertexWindow, uvFieldPinAlternating, native, D]
  rw [hNative, uvFieldPinAlternating_sub]
  apply congrArg (fun c => uvFieldPinAlternating G D c j)
  funext d α x
  exact physicalT3_uvNativeJetHistoryVertexWindow_sub_eq_sameTree_cut_of_readbacks F β ξ hT G frame O ix
    cut r k d U α x (principal d α x) (shortChange d α x) (length d α x) (planar d α x) (exit d α x)
    (hShort d α x) (hPlane d α x)

end TiltedIsing.Impl.RG.Packet3
