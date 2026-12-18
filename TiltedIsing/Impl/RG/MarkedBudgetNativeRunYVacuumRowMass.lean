-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumChannel
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAddress
import TiltedIsing.Impl.RG.SignedLatticeReadout
import Mathlib.Tactic

/-! # Fixed-allocation vacuum summability for the physical Route B run -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The native fixed-mark vacuum bound supplies the absolute rows of the
physical Item 5 scalar readout at each prescribed source allocation. -/
theorem p8YAllocationRowsSummableAt_of_nativeFixedMarkBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hAnalytic : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0)
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hBudget : T.RunningVacuumFixedMarkBudget j κ B) :
    P8YAllocationRowsSummableAt (T := T) j := by
  classical
  unfold P8YAllocationRowsSummableAt
  dsimp only
  intro m e r c o
  let l : SourceWord := List.ofFn e
  let V : SourceWord → Raw := fun word n α x => T.signedLatticeReadout j n α x word.get
  let g := sourceRGPairing T.native T.shells j
  let s := infraredScale T.native.shell j
  let J := JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex
  let first : Fin l.length := ⟨0, by simp [l]⟩
  let K (i : Fin (r + 1)) := subword l o i
  let sources (i : Fin (r + 1)) := item5SubwordSlotEquiv l o i
  let weight := (s ^ 2) ^ r *
    sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) l.get
  let factor : ℂ := (((r + 1).factorial : ℂ)⁻¹ * (l.length.factorial : ℂ)⁻¹ *
      ∏ i, (((K i).length.factorial : ℕ) : ℂ))
  have hw : 0 < weight := by
    have hs : 0 < s := G.scale_pos
    unfold weight sourceRGFixedMarkOutgoingWeight
    positivity
  have hChild (i : Fin (r + 1)) (α : Fin (c.family.words i).length → JetLeg)
      (x : Fin (c.family.words i).length → ℤ × ℤ) :
      T.runningVacuumChild j (c.mask i) α x (fun k => l.get (sources i k).val) =
        sourceRGRawMaskedInput c.family c.mask (fun i => V (K i)) i α x := by
    have hSlots : (fun k => l.get (sources i k).val) = (K i).get :=
      funext fun k => (item5_get_subwordSlotEquiv l o i k).symm
    rw [hSlots, T.runningVacuumChild_eq_maskedInput j _ _ _ _ hAnalytic]
    unfold sourceRGRawMaskedInput V
    rfl
  change Summable (fun a : BulkVacuumOccurrences c × J => ‖bulkVacuumBBFRow g V l
    ⟨r, c, o, a.1, a.2⟩‖)
  apply (Equiv.prodComm J (BulkVacuumOccurrences c)).summable_iff.mp
  change Summable (fun a : J × BulkVacuumOccurrences c => ‖bulkVacuumBBFRow g V l
    ⟨r, c, o, a.2, a.1⟩‖)
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun h => ?_, Summable.of_finite⟩
  have hNative := (T.runningVacuumChannel_sum_le_of_fixedMarkBudget j σ hσ hMarked hρ
    hU B G hpoint c.vacuum c.family c.degree c.length c.mask h
    (o first) o l.get (fun i => (K i).length) sources first rfl ∅
    (fun i => False.elim (Finset.notMem_empty i.val i.property))
    (fun i => False.elim (Finset.notMem_empty i.val i.property)) hAnalytic hBudget).1
  let channel (z : BulkVacuumOccurrences c) :=
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast c.vacuum i).elim0)
      (fun i => (Fin.cast c.vacuum i).elim0)
    jetKernelOneStepDatumNormalization c.family *
      (jetKernelOneStepInputProduct c.family
        (sourceRGRawMaskedInput c.family c.mask (fun i => V (K i))) occ *
        renormalizedVertexBBFChannel c.family (jetKernelOneStepCovariance g.value z)
          h.1.val h.2.val)
  have hInput : (fun i α x => T.runningVacuumChild j (c.mask i) α x
      (fun k => l.get (sources i k).val)) =
        sourceRGRawMaskedInput c.family c.mask (fun i => V (K i)) :=
    funext fun i => funext fun α => funext fun x => hChild i α x
  have hChannel : Summable (fun z : BulkVacuumOccurrences c => weight * ‖channel z‖) := by
    apply hNative.congr
    intro z
    dsimp only at *
    unfold channel
    simp only [Function.comp_def]
    rw [hInput]
  refine (hChannel.mul_left (‖factor‖ / weight)).congr fun z => ?_
  have hRow : bulkVacuumBBFRow g V l ⟨r, c, o, z, h⟩ = factor * channel z := by
    simp only [bulkVacuumBBFRow, factor, channel, K, mul_assoc]
  calc
    _ = ‖factor‖ * ‖channel z‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hw.ne']
    _ = _ := (norm_mul factor (channel z)).symm.trans (congrArg norm hRow.symm)

end TiltedIsing.Impl.RG
