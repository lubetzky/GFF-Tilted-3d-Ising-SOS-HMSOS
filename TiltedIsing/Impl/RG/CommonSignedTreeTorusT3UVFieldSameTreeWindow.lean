-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeHistory

/-! # Comparison on the original derivative-labelled native window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped BigOperators
open scoped Classical Matrix FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The histories used by the native derivative window at positive
connected order. The outgoing assignment is fixed as in the native
coefficient formula. -/
abbrev UVNativeFieldHistory (T : RGTorusShape) (k : ℕ) :=
  {h : PhysicalTorusOuterHistory
    ((∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
    (k+1) 1 // h.2.2.2.2 = fun _ => 0}

/-- Receive one emitting slot on the native degree-matched word. The
ordered derivative label and the receiving site are tested before the
exterior map, including when several slots use the same site. -/
@[expose] noncomputable def uvNativeFieldHistoryReceiving
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2)
    (z : JetLeg × Q[T]) : ℂ :=
  let τ := G.flavorTwist O
  let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 q
  let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
  let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
  let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
  let B := B₀ * M
  let W := W₀ * M
  let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
  let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
  let lift := physicalTorusUVSiteLift cut G.twist r G.sites
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
    (lift (physicalTorusOuterWordVector p)) z

/-- One original native field summand, before alternating or pinning
the exterior word. A zero from the degree test stays in its original
history slot. -/
@[expose] noncomputable def uvNativeFieldHistoryRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ :=
  let covariance := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
  if e : d = physicalT3OuterEmittedDegree h.val then
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let p := physicalT3OuterEmittingLabel h.val
    b * ∏ i, uvNativeFieldHistoryReceiving G frame O ix cut r (p i)
      (α (Fin.cast e.symm i), x (Fin.cast e.symm i))
  else 0

/-- At the emitting degree the original history row equals the BBF
product on that native forest. Its endpoint sequence consists of the
primitive amplitudes followed by the actual receiving coefficients. -/
theorem uvNativeFieldHistoryRow_eq_sameTreeProduct
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (h : UVNativeFieldHistory T k)
    (α : Fin (physicalT3OuterEmittedDegree h.val) → JetLeg)
    (x : Fin (physicalT3OuterEmittedDegree h.val) → Q[T]) :
    let word := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let endpoint (i : Fin (k+1)) :=
      physicalTorusOuterAmplitude F β ξ hT cut G.twist
        (torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0) (h.val.1 i)
    let hist := h.val.2.2.2.1.val
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let receive i := uvNativeFieldHistoryReceiving G frame O ix cut r
      (physicalT3OuterEmittingLabel h.val i) (α i, x i)
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x =
      outerBBFProduct h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
        (Fin.append endpoint receive) (C.submatrix b w) := by
  intro word label role f b w endpoint hist sign C receive
  have hRead := uvFieldNativeAllocatedRow_eq_sameTreeProduct F β ξ hT cut G.twist C h.val receive
  simpa only [uvNativeFieldHistoryRow, eq_self, dite_true, Fin.cast_eq_self, receive] using hRead

/-- The original native vertex mask is exactly the predicate that all
owners of the history belong to the endpoint window. -/
theorem physicalT3_uvNativeJetHistoryVertexWindow_eq_sum_mask
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k d : ℕ) (U : Finset (UVNativeFieldEndpoint T))
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U α x =
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U),
        uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  rw [Finset.sum_filter]
  rfl

private theorem uvField_sum_sub_eq_cut {H : Type*} (mask : Finset H)
    (native principal shortChange : H → ℂ) (length : H → Option ℝ) (R : ℝ)
    (planar exit : ℂ)
    (hShort : ∀ h ∈ mask, ∀ L, length h = some L → L < R →
      native h - principal h = shortChange h)
    (hPlane : planar = (∑ h ∈ mask, principal h) - exit) :
    (∑ h ∈ mask, native h) - planar =
      (∑ h ∈ mask, if (length h).any (fun L => decide (L < R)) then shortChange h else 0) +
      (∑ h ∈ mask, if (length h).any (fun L => decide (R ≤ L)) then native h - principal h else 0) +
      (∑ h ∈ mask, if (length h).isNone then native h - principal h else 0) + exit := by
  have hd : (∑ h ∈ mask, native h) - planar = (∑ h ∈ mask, (native h - principal h)) + exit := by
    rw [hPlane, Finset.sum_sub_distrib]
    ring
  rw [hd]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  cases hL : length h with
  | none => simp
  | some L =>
    by_cases hs : L < R
    · simp [hs, not_le.mpr hs, hShort h hh L hL hs]
    · simp [hs, le_of_not_gt hs]

/-- Subtract a principal row on each retained native history, using
one cut on that history. The short and long sets share this cut. The
exceptional class carries the full difference if length is undefined.
A principal omission is signed according to the independent readback. -/
theorem physicalT3_uvNativeJetHistoryVertexWindow_sub_eq_sameTree_cut_of_readbacks
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k d : ℕ) (U : Finset (UVNativeFieldEndpoint T))
    (α : Fin d → JetLeg) (x : Fin d → Q[T])
    (principal shortChange : UVNativeFieldHistory T k → ℂ)
    (length : UVNativeFieldHistory T k → Option ℝ) (planar exit : ℂ) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U)
    let R := vacuumTreeSystole T / 4
    let difference h := uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x - principal h
    (∀ h ∈ mask, ∀ L, length h = some L → L < R → difference h = shortChange h) →
    planar = (∑ h ∈ mask, principal h) - exit →
    physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U α x - planar =
      (∑ h ∈ mask, if (length h).any (fun L => decide (L < R)) then shortChange h else 0) +
      (∑ h ∈ mask, if (length h).any (fun L => decide (R ≤ L)) then difference h else 0) +
      (∑ h ∈ mask, if (length h).isNone then difference h else 0) + exit := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  intro mask R difference hShort hPlane
  let native (h : H) := uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x
  have hNative :
      physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U α x =
        ∑ h ∈ mask, native h :=
    physicalT3_uvNativeJetHistoryVertexWindow_eq_sum_mask F β ξ hT G frame O ix cut r k d U α x
  rw [hNative]
  exact uvField_sum_sub_eq_cut mask native principal shortChange length R planar exit hShort hPlane

end TiltedIsing.Impl.RG.Packet3
