-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalHistoryReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreePin

/-! # Signed first changes on the original field history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The native-grid derivative row uses the same signed history formula as
the section row, evaluated with the native absorbed covariance and native
outgoing lift. -/
theorem uvNativeFieldHistoryRow_eq_principalHistoryRow_at_native
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x =
      uvFieldPrincipalHistoryRow F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0)
        (uvNativeFieldHistoryReceiving G frame O ix cut r) h (fun j => (α j, x j)) := by
  simp only [uvNativeFieldHistoryRow, uvFieldPrincipalHistoryRow]

/-- The signed marked terms on an original history, with receivers in
emitting order. A degree mismatch contributes zero. -/
@[expose] noncomputable def uvFieldPrincipalHistoryFirstChanges
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*} (receive receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (word : Fin d → A) : ℂ :=
  if e : d = physicalT3OuterEmittedDegree h.val then
    let words := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let endpoint (i : Fin (k+1)) :=
      physicalTorusOuterAmplitude F β ξ hT cut y
        (torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0) (h.val.1 i)
    let hist := h.val.2.2.2.1.val
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let outgoing (R : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
        (j : Fin (physicalT3OuterEmittedDegree h.val)) :=
      R (physicalT3OuterEmittingLabel h.val j) (word (Fin.cast e.symm j))
    ∑ i, outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
      (Fin.append endpoint (outgoing receive)) (Fin.append endpoint (outgoing receiveₚ))
      (C.submatrix b w) (Cₚ.submatrix b w) i
  else 0

/-- The difference of the two ordered field rows is the signed first-change
sum on the original native forest. The principal covariance and receiver
are evaluated on the same deleted and emitting slots, respectively. The
residual determinant stays grouped in every column term. -/
theorem uvFieldPrincipalHistoryRows_sub_eq_firstChanges
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*} (receive receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (word : Fin d → A) :
    uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h word -
      uvFieldPrincipalHistoryRow F β ξ hT cut y Cₚ receiveₚ h word =
      uvFieldPrincipalHistoryFirstChanges F β ξ hT cut y C Cₚ receive receiveₚ h word := by
  by_cases e : d = physicalT3OuterEmittedDegree h.val
  · let outgoing (R : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
        (j : Fin (physicalT3OuterEmittedDegree h.val)) :=
      R (physicalT3OuterEmittingLabel h.val j) (word (Fin.cast e.symm j))
    simp only [uvFieldPrincipalHistoryRow, uvFieldPrincipalHistoryFirstChanges, dite_eq_left e]
    have hNative := uvFieldNativeAllocatedRow_eq_sameTreeProduct F β ξ hT cut y C
      h.val (outgoing receive)
    have hPrincipal := uvFieldNativeAllocatedRow_eq_sameTreeProduct F β ξ hT cut y Cₚ
      h.val (outgoing receiveₚ)
    refine (congrArg₂ (fun a b : ℂ => a - b) hNative hPrincipal).trans ?_
    exact outerBBFProduct_sub_eq_sum_firstChanges _ h.val.2.2.1.property _ _ _ _ _ _ _ _
  · simp only [uvFieldPrincipalHistoryRow, uvFieldPrincipalHistoryFirstChanges, dite_eq_right e, sub_zero]

/-- Apply the native-history telescope at a first-leg-pinned derivative
coordinate after a principal readback on the matched mask. Short marks,
long differences and exceptional histories use a single length on the
native carrier. The signed planar exit is tested in the same gauge. -/
theorem physicalT3_uvPinnedNativeJetVertexWindow_sub_eq_markedCut_of_principalReadback
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (U : Finset (UVNativeFieldEndpoint T))
    (Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × Q[T] → ℂ)
    (length : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) →
      UVNativeFieldHistory T k → Option ℝ)
    (planar exit : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ)
    (j : FiniteVolumeJetIndex Γ[T]) :
    let H := UVNativeFieldHistory T k
    let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U)
    let R := vacuumTreeSystole T / 4
    let D := physicalNativeShellChart (movingNativeChart O)
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let receive := uvNativeFieldHistoryReceiving G frame O ix cut r
    let principal (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) (h : H) :=
      uvFieldPrincipalHistoryRow F β ξ hT cut G.twist Cₚ receiveₚ h (fun i => (α i, x i))
    let short (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) (h : H) :=
      uvFieldPrincipalHistoryFirstChanges F β ξ hT cut G.twist C Cₚ receive receiveₚ h
        (fun i => (α i, x i))
    let difference d α x h :=
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x - principal d α x h
    (∀ d α x, planar d α x = (∑ h ∈ mask, principal d α x h) - exit d α x) →
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k+1) j -
      uvFieldPinAlternating G D planar j =
      uvFieldPinAlternating G D (fun d α x =>
        (∑ h ∈ mask, if (length d α x h).any (fun L => decide (L < R))
          then short d α x h else 0) +
        (∑ h ∈ mask, if (length d α x h).any (fun L => decide (R ≤ L))
          then difference d α x h else 0) +
        (∑ h ∈ mask, if (length d α x h).isNone then difference d α x h else 0) +
        exit d α x) j := by
  intro H hFintype mask R D C receive principal short difference hPlane
  let : Fintype H := hFintype
  have hShort (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) (h : H) :
      difference d α x h = short d α x h := by
    have hNative := uvNativeFieldHistoryRow_eq_principalHistoryRow_at_native F β ξ hT G frame O
      ix cut r h α x
    have hMark := uvFieldPrincipalHistoryRows_sub_eq_firstChanges F β ξ hT cut G.twist C Cₚ
      receive receiveₚ h (fun i => (α i, x i))
    exact (congrArg (fun v => v - principal d α x h) hNative).trans hMark
  exact physicalT3_uvPinnedNativeJetVertexWindow_sub_eq_sameTree_cut_of_wordReadbacks
    F β ξ hT G frame O ix cut r k U principal short length planar exit j
    (fun d α x h _ _ _ _ => hShort d α x h) hPlane

end TiltedIsing.Impl.RG.Packet3
