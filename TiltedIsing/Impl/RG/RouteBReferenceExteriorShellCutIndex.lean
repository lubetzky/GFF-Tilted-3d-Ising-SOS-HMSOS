-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceExteriorShellBranches
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage

/-! # Align native shell and incoming-parent cut indices -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A single-word exterior remainder only uses the colours of the tag.
The derivative slots are read from the supplied native directions. -/
theorem packet9RouteB_retainedCutReceiver_eq_of_colors
    {f n : ℕ} (D : AdaptedInfraredCutoffData)
    (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)
    {β γ : ReceiverLegs n} (h : ∀ k, (β k).1 = (γ k).1)
    (ds : Fin n → List (Fin 2)) (U : VM n 0) :
    packet9RouteB_retainedCutReceiver D α p β ds U =
      packet9RouteB_retainedCutReceiver D α p γ ds U := by
  classical
  unfold packet9RouteB_retainedCutReceiver
  split
  · simp only [receiverAlt_singleWord, funext h]
  · rfl

private abbrev SectorCut {I : Fin 2 → Type} (L : NativePositionWordLabels I)
    {r : ℕ} (s : Fin (r+1) → Fin 2) :=
  Σ t : (∀ k, I (s k)),
    {K : NativePositionRetainedSubset (fun k => L.degree _ (t k)) (fun k => L.colors _ (t k)) //
      0 < K.pairs}

private noncomputable def sectorCutRemainder
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {f r : ℕ} (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)
    {s : Fin (r+1) → Fin 2} (q : SectorCut L s) : ℂ :=
  let K := q.2.val
  let d := fun k => L.directions _ (q.1 k)
  let U := K.coefficient (nativePositionShellGeometryP D g j) 0 d Fin.elim0
    (fun k => Y _ (q.1 k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)
  packet9RouteB_retainedCutReceiver D α p (fun k => (K.colors k, receiverJet [] (by decide)))
    (K.directions d) U

private noncomputable def ordinarySlotsEquiv
    {I : Fin 2 → Type} (L : NativePositionWordLabels I)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    {r : ℕ} (t : Fin (r+1) → I 0) :
    ContractedCut (nativePositionGroupedWordIndex L hd ∘ t) ≃
      {K : NativePositionRetainedSubset (fun k => L.degree 0 (t k)) (fun k => L.colors 0 (t k)) //
        0 < K.pairs} :=
  Equiv.subtypeEquiv
    (nativePositionRetainedSubsetSlotsEquiv (fun k => L.even 0 (t k)) (fun k => L.colors 0 (t k)))
    (fun _ => Iff.rfl)

private theorem sectorCutRemainder_const
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {f r : ℕ} (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)
    (t : Fin (r+1) → I 0) (b : ContractedCut (nativePositionGroupedWordIndex L hd ∘ t)) :
    sectorCutRemainder L Y D g j α p (s := fun _ => 0) ⟨t,ordinarySlotsEquiv L hd t b⟩ =
      packet9RouteB_nativeParentCutReceiver L Y hd D g j α p t b := by
  unfold sectorCutRemainder packet9RouteB_nativeParentCutReceiver
  have hSource : (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0) = noSource r := Subsingleton.elim _ _
  simp only [ordinarySlotsEquiv, nativePositionRetainedSubsetSlotsEquiv,
    Nat.cast_add, Nat.cast_one, hSource]
  apply packet9RouteB_retainedCutReceiver_eq_of_colors
  intro k
  rfl

/-- The raw positively contracted terms of the actual native shell have
the same exterior series as the native-parent terms. -/
theorem packet9RouteB_nativeOrdinaryCutReceiver_tsum_eq
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {f : ℕ} (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane) :
    (∑' q : Packet9RouteBNativeOrdinaryCut L,
      packet9RouteB_retainedCutReceiver D α p
        (fun k => (q.2.2.val.colors k, receiverJet [] (by decide)))
        (q.2.2.val.directions (fun k => L.directions _ (q.2.1 k)))
        (packet9RouteB_nativeOrdinaryCutRow L D g j Y q)) =
    ∑' q : Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (nativePositionGroupedWordIndex L hd ∘ t),
      packet9RouteB_nativeParentCutReceiver L Y hd D g j α p q.2.1 q.2.2 := by
  let a (r : ℕ) := fun s : Fin (r+1) → Fin 2 => SectorCut L s
  let E (r : ℕ) : a r (nativePositionTupleSector 0) ≃ a r (fun _ => 0) :=
    Equiv.cast (congrArg (a r) (funext nativePositionTupleSector_zero))
  let slots (r : ℕ) := Equiv.sigmaCongrRight fun t : Fin (r+1) → I 0 => ordinarySlotsEquiv L hd t
  let e := Equiv.sigmaCongrRight fun r => (E r).trans (slots r).symm
  let read (q : Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (nativePositionGroupedWordIndex L hd ∘ t)) :=
    packet9RouteB_nativeParentCutReceiver L Y hd D g j α p q.2.1 q.2.2
  rw [← e.tsum_eq read]
  refine tsum_congr fun ⟨r,q⟩ => ?_
  have hsrc : (nativePositionTupleSource (m := 0) (r := r)) = Fin.elim0 :=
    funext fun k => k.elim0
  have hSector (s s' : Fin (r+1) → Fin 2) (h : s = s') (x : a r s) :
      sectorCutRemainder L Y D g j α p x =
        sectorCutRemainder L Y D g j α p (Equiv.cast (congrArg (a r) h) x) := by
    subst s'
    rfl
  let preimage := (slots r).symm (E r q)
  change _ = read ⟨r,preimage⟩
  calc
    _ = sectorCutRemainder L Y D g j α p q := by
      simp only [sectorCutRemainder, packet9RouteB_nativeOrdinaryCutRow, hsrc]
    _ = sectorCutRemainder L Y D g j α p (E r q) :=
      hSector _ _ (funext nativePositionTupleSector_zero) q
    _ = sectorCutRemainder L Y D g j α p ((slots r) preimage) :=
      congrArg (sectorCutRemainder L Y D g j α p) ((slots r).apply_symm_apply (E r q)).symm
    _ = _ := sectorCutRemainder_const L Y hd D g j α p preimage.1 preimage.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
