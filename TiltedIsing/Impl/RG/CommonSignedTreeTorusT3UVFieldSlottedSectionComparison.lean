-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalWindowGauge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionImageReceiving

/-! # Same-tree comparison with slot-specific principal receiving maps -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

private theorem uvField_prod_slot_div {d l : ℕ} (e : d = l) (σ : Equiv.Perm (Fin d))
    (b : ℂ) (v : Fin l → Fin d → ℂ) (gauge : Fin d → ℂ) :
    (b * ∏ j, v j (σ (Fin.cast e.symm j)) / gauge (σ (Fin.cast e.symm j))) =
      (b * ∏ j, v j (σ (Fin.cast e.symm j))) / ∏ i, gauge i := by
  rw [Finset.prod_div_distrib, ← mul_div_assoc]
  exact congrArg (fun z => (b * ∏ j, v j (σ (Fin.cast e.symm j))) / z)
    (Equiv.prod_comp ((finCongr e.symm).trans σ) gauge)

/-- Read the native ordered histories in chart units. The slot-specific
gauge lets the principal receiving map remember the original pinned slot
through every signed exterior permutation. -/
theorem uvFieldNativeSlottedHistory_eq_div_gauge
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (α : Fin d → JetLeg) (x : Fin d → Q[T])
    (gauge : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let receive := uvNativeFieldHistoryReceiving G frame O ix cut r
    uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C
      (fun p i => receive p (α i, x i) / gauge i) h σ =
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h (α ∘ σ) (x ∘ σ) / ∏ i, gauge i := by
  intro C receive
  rw [uvNativeFieldHistoryRow_eq_principalHistoryRow_at_native]
  by_cases e : d = physicalT3OuterEmittedDegree h.val
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_left e, Function.comp_apply]
    exact uvField_prod_slot_div e σ _
      (fun j i => receive (physicalT3OuterEmittingLabel h.val j) (α i, x i)) gauge
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_right e, zero_div]

private theorem uvField_cut_difference {R : ℝ} {len : Option ℝ} {n p s : ℂ}
    (h : n - p = s) :
    (if len.any (fun L => decide (L < R)) then s else 0) +
      (if len.any (fun L => decide (R ≤ L)) then n-p else 0) +
      (if len.isNone then n-p else 0) = n - p := by
  cases len with
  | none => simp
  | some L =>
    by_cases hL : L < R
    · simp [hL, not_le.mpr hL, h]
    · simp [hL, le_of_not_gt hL]

/-- The matched native and principal histories use one native length
cut. All receivers are on the original slots, with the principal
receiver obtained by summing the section lifts independently at each
nonroot slot. Add the missing native owner sum and the signed planar
primitive omission once each. -/
@[expose] noncomputable def uvFieldSlottedSectionComparison
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (U V : Finset (UVNativeFieldEndpoint T))
    (Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (j : FiniteVolumeJetIndex Γ[T])
    (receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → Fin (j.1+2) → ℂ)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ)
    (planeExit : ℂ) : ℂ :=
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ V)
  let R := vacuumTreeSystole T / 4
  let D := physicalNativeShellChart (movingNativeChart O)
  let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
  let x : Fin (j.1+2) → Q[T] := Fin.cons 0 j.2.2
  let gauge : Fin (j.1+2) → ℂ := Fin.cons 1 (fun i =>
    finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (j.2.1 i.succ).1 (j.2.2 i))
  let receive p i := uvNativeFieldHistoryReceiving G frame O ix cut r p (j.2.1 i,x i) / gauge i
  let n (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h σ
  let p (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvFieldPrincipalHistoryRow F β ξ hT cut G.twist Cₚ receiveₚ h σ
  let s (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvFieldPrincipalHistoryFirstChanges F β ξ hT cut G.twist C Cₚ receive receiveₚ h σ
  (∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) * ∑ h ∈ mask,
    ((if (len σ h).any (fun L => decide (L < R)) then s σ h else 0) +
    (if (len σ h).any (fun L => decide (R ≤ L)) then n σ h - p σ h else 0) +
    (if (len σ h).isNone then n σ h - p σ h else 0))) +
  uvFieldPinAlternating G D (fun d α x =>
    ∑ h ∈ Finset.univ.filter (fun h : H =>
      (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V),
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x) j + planeExit

/-- A positive-order finite section uses the signed native-minus-principal
sum plus the two omissions. The comparison is at the pinned coordinate,
before the exterior projection. -/
theorem uvFieldSlottedSectionComparison_eq_sub_of_readback
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (U V : Finset (UVNativeFieldEndpoint T)) (hVU : V ⊆ U)
    (Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (j : FiniteVolumeJetIndex Γ[T])
    (receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → Fin (j.1+2) → ℂ)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ)
    (plane planeExit : ℂ) :
    let H := UVNativeFieldHistory T k
    letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    (∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) *
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ V),
        uvFieldPrincipalHistoryRow F β ξ hT cut G.twist Cₚ receiveₚ h σ) = plane + planeExit →
    uvFieldSlottedSectionComparison F β ξ hT G frame O ix cut r k U V Cₚ j receiveₚ len planeExit =
      physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k+1) j - plane := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  intro hRead
  let D := physicalNativeShellChart (movingNativeChart O)
  let x : Fin (j.1+2) → Q[T] := Fin.cons 0 j.2.2
  let gauge : Fin (j.1+2) → ℂ := Fin.cons 1 (fun i =>
    finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (j.2.1 i.succ).1 (j.2.2 i))
  let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ V)
  let N (S : Finset (UVNativeFieldEndpoint T)) :=
    physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r S (k+1) j
  let native (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h (j.2.1 ∘ σ) (x ∘ σ)
  let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
  let receive p i := uvNativeFieldHistoryReceiving G frame O ix cut r p (j.2.1 i,x i) / gauge i
  let nativeSlot (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvFieldPrincipalHistoryRow F β ξ hT cut G.twist C receive h σ
  let principal (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvFieldPrincipalHistoryRow F β ξ hT cut G.twist Cₚ receiveₚ h σ
  have hNative σ h : nativeSlot σ h = native σ h / ∏ i, gauge i :=
    uvFieldNativeSlottedHistory_eq_div_gauge F β ξ hT G frame O ix cut r h j.2.1 x gauge σ
  have hTest : N V = ∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) *
      ∑ h ∈ mask, nativeSlot σ h := by
    let raw (d : ℕ) (a : Fin d → JetLeg) (x : Fin d → Q[T]) :=
      physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d V a x
    have hRaw : raw = fun d a x =>
        ∑ h ∈ mask, uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h a x :=
      funext fun d => funext fun a => funext fun x =>
        physicalT3_uvNativeJetHistoryVertexWindow_eq_sum_mask F β ξ hT G frame O ix cut r k d V a x
    have hN : N V = uvFieldPinAlternating G D (fun d a x =>
        ∑ h ∈ mask, uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h a x) j := by
      calc
        N V = uvFieldPinAlternating G D raw j := by
          simp only [N, physicalT3UVPinnedNativeJetVertexWindow, uvFieldPinAlternating, D, raw]
        _ = _ := congrArg (fun f => uvFieldPinAlternating G D f j) hRaw
    rw [hN, uvFieldPinAlternating_eq_signedSum_div_gauge]
    have hg : (∏ i, gauge i) = ∏ i, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
        (j.2.1 i.succ).1 (j.2.2 i) := by
      simp only [Fin.prod_univ_succ, gauge, Fin.cons_zero, Fin.cons_succ, one_mul]
    simp only [hNative, Finset.sum_div, mul_div_assoc, hg, native, x]
  have hExit := physicalT3_uvPinnedNativeJetVertexWindow_sub_matchedMask_eq_exit
    F β ξ hT G frame O ix cut r k U V hVU j
  let changes (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvFieldPrincipalHistoryFirstChanges F β ξ hT cut G.twist C Cₚ receive receiveₚ h σ
  let R := vacuumTreeSystole T / 4
  let cutSum := ∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) * ∑ h ∈ mask,
    ((if (len σ h).any (fun L => decide (L < R)) then changes σ h else 0) +
      (if (len σ h).any (fun L => decide (R ≤ L)) then nativeSlot σ h - principal σ h else 0) +
      (if (len σ h).isNone then nativeSlot σ h - principal σ h else 0))
  have hCut : cutSum = ∑ σ : Equiv.Perm (Fin (j.1+2)), (σ.sign : ℂ) * ∑ h ∈ mask,
      (nativeSlot σ h - principal σ h) := by
    apply Finset.sum_congr rfl
    intro σ _
    apply congrArg ((σ.sign : ℂ) * ·)
    exact Finset.sum_congr rfl fun h _ =>
      uvField_cut_difference (R := R) (len := len σ h)
        (uvFieldPrincipalHistoryRows_sub_eq_firstChanges F β ξ hT cut G.twist
          C Cₚ receive receiveₚ h σ)
  have hCutRead : cutSum = N V - (plane + planeExit) := by
    rw [hCut]
    simp only [Finset.sum_sub_distrib, mul_sub]
    exact congrArg₂ (· - ·) hTest.symm hRead
  let missing := uvFieldPinAlternating G D (fun d a x =>
    ∑ h ∈ Finset.univ.filter (fun h : H =>
      (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V),
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h a x) j
  have hMissing : missing = N U - N V := hExit.symm
  calc
    _ = cutSum + missing + planeExit := rfl
    _ = (N V - (plane + planeExit)) + (N U - N V) + planeExit :=
      congrArg₂ (fun a b : ℂ => a + b + planeExit) hCutRead hMissing
    _ = _ := by abel

end TiltedIsing.Impl.RG.Packet3
